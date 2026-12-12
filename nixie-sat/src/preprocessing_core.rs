//! Preprocessing techniques for SAT solving
//!
//! This module implements various preprocessing and simplification techniques:
//! - Blocked Clause Elimination (BCE)
//! - Variable Elimination (VE)
//! - Subsumption Elimination
//! - Pure Literal Elimination
//! - Self-Subsuming Resolution

use crate::clause::{ClauseDatabase, ClauseId};
use crate::literal::{Lit, Var};
use crate::prelude::*;

/// Occurrence list: maps literals to clauses containing them
#[derive(Debug, Clone)]
struct OccurrenceList {
    /// occurrences[lit] = list of clause IDs containing lit
    occurrences: Vec<Vec<ClauseId>>,
}

impl OccurrenceList {
    fn new(num_vars: usize) -> Self {
        Self {
            occurrences: vec![Vec::new(); num_vars * 2],
        }
    }

    fn add(&mut self, lit: Lit, clause_id: ClauseId) {
        self.occurrences[lit.code() as usize].push(clause_id);
    }

    fn get(&self, lit: Lit) -> &[ClauseId] {
        &self.occurrences[lit.code() as usize]
    }

    fn remove(&mut self, lit: Lit, clause_id: ClauseId) {
        let list = &mut self.occurrences[lit.code() as usize];
        if let Some(pos) = list.iter().position(|&id| id == clause_id) {
            list.swap_remove(pos);
        }
    }

    fn clear(&mut self) {
        for list in &mut self.occurrences {
            list.clear();
        }
    }
}

/// Preprocessing context
#[derive(Debug)]
pub struct Preprocessor {
    /// Number of variables
    num_vars: usize,
    /// Occurrence lists
    occurrences: OccurrenceList,
    /// Eliminated variables
    eliminated: HashSet<Var>,
    /// Clauses to remove
    removed_clauses: HashSet<ClauseId>,
    /// Pure literals whose clauses were removed by [`Self::pure_literal_elimination`].
    ///
    /// Deleting a pure literal's clauses is only satisfiability-preserving if the
    /// literal is fixed to its satisfying polarity in the reconstructed model;
    /// otherwise the reported model can falsify a deleted (but still asserted)
    /// original clause. The caller must apply these to the model.
    eliminated_pure_literals: Vec<Lit>,
}

impl Preprocessor {
    /// Test-visible passthrough to the occurrence list
    /// ([`OccurrenceList::occurrences_of`]).
    #[doc(hidden)]
    #[must_use]
    pub fn occurrences_of(&self, lit: Lit) -> &[ClauseId] {
        self.occurrences.get(lit)
    }

    /// Create a new preprocessor
    pub fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            occurrences: OccurrenceList::new(num_vars),
            eliminated: HashSet::new(),
            removed_clauses: HashSet::new(),
            eliminated_pure_literals: Vec::new(),
        }
    }

    /// Pure literals recorded during the last (and any prior) call to
    /// [`Self::pure_literal_elimination`]. Each must be fixed to its polarity
    /// (true) in the reconstructed model so the deleted clauses stay satisfied.
    #[must_use]
    pub fn eliminated_pure_literals(&self) -> &[Lit] {
        &self.eliminated_pure_literals
    }

    /// Build occurrence lists from clause database.
    ///
    /// The loop bound must be the **slot count** (`num_slots`), not
    /// `ClauseDatabase::len()`: `len()` returns the number of *live* clauses,
    /// which shrinks with every deletion, so using it as a slot bound made
    /// every clause stored at a slot index ≥ the live count invisible.  A
    /// pure-literal pass running over such a torn view classified variables
    /// as pure when their only opposite-polarity occurrences lived in the
    /// invisible tail, pinned them to the wrong polarity in the model
    /// reconstruction, and produced a **false `sat` with a model violating
    /// the input** (reproducer: `j3037_10_mdd_bm1` under BVE+ELS+inprocessing;
    /// the same torn bound also hid clauses from subsumption and the
    /// watch-rebuild pass).  All five `0..len()` slot walks in this file had
    /// the bug.
    pub fn build_occurrences(&mut self, clauses: &ClauseDatabase) {
        self.occurrences.clear();
        for i in 0..clauses.num_slots() {
            let clause_id = ClauseId::new(i as u32);
            if let Some(clause) = clauses.get(clause_id)
                && !clause.deleted
            {
                for &lit in clause.lits {
                    self.occurrences.add(lit, clause_id);
                }
            }
        }
    }

    /// Check if a clause is a tautology (contains both l and ~l)
    fn is_tautology(lits: &[Lit]) -> bool {
        let mut seen = HashSet::new();
        for &lit in lits {
            if seen.contains(&lit.negate()) {
                return true;
            }
            seen.insert(lit);
        }
        false
    }

    /// Check if clause C is blocked on literal l
    ///
    /// A clause C is blocked on literal l ∈ C if for every clause D with ~l ∈ D,
    /// the resolvent of C and D on l is a tautology.
    fn is_blocked(&self, clause_lits: &[Lit], blocking_lit: Lit, clauses: &ClauseDatabase) -> bool {
        // Get all clauses containing ~blocking_lit
        let neg_lit = blocking_lit.negate();

        for &other_clause_id in self.occurrences.get(neg_lit) {
            if let Some(other_clause) = clauses.get(other_clause_id) {
                if other_clause.deleted {
                    continue;
                }

                // Compute resolvent: (C \ {l}) ∪ (D \ {~l})
                let mut resolvent = Vec::new();

                // Add literals from C except blocking_lit
                for &lit in clause_lits {
                    if lit != blocking_lit {
                        resolvent.push(lit);
                    }
                }

                // Add literals from D except ~blocking_lit
                for &lit in other_clause.lits {
                    if lit != neg_lit {
                        resolvent.push(lit);
                    }
                }

                // Check if resolvent is a tautology
                if !Self::is_tautology(&resolvent) {
                    return false;
                }
            }
        }

        true
    }

    /// Blocked Clause Elimination
    ///
    /// Remove clauses that are blocked on some literal.
    /// Returns the number of clauses eliminated.
    pub fn blocked_clause_elimination(&mut self, clauses: &mut ClauseDatabase) -> usize {
        let mut eliminated = 0;
        self.build_occurrences(clauses);

        // Try to eliminate each clause
        let clause_ids: Vec<_> = (0..clauses.num_slots())
            .map(|i| ClauseId::new(i as u32))
            .collect();

        for clause_id in clause_ids {
            if self.removed_clauses.contains(&clause_id) {
                continue;
            }

            let lits: Vec<Lit> = if let Some(clause) = clauses.get(clause_id) {
                if clause.deleted || clause.learned {
                    continue;
                }
                clause.lits.to_vec()
            } else {
                continue;
            };

            // Try each literal as blocking literal
            {
                for &lit in lits.iter() {
                    if self.is_blocked(&lits, lit, clauses) {
                        // Mark clause for removal
                        clauses.mark_deleted_raw(clause_id);
                        self.removed_clauses.insert(clause_id);
                        eliminated += 1;

                        // Update occurrence lists
                        for &l in lits.iter() {
                            self.occurrences.remove(l, clause_id);
                        }
                        break;
                    }
                }
            }
        }

        eliminated
    }

    /// Pure Literal Elimination
    ///
    /// A pure literal is one that appears only in positive or only in negative form.
    /// All clauses containing a pure literal can be satisfied and removed.
    /// Returns the number of clauses eliminated.
    pub fn pure_literal_elimination(
        &mut self,
        clauses: &mut ClauseDatabase,
        assigned: &[bool],
    ) -> usize {
        let mut eliminated = 0;
        self.build_occurrences(clauses);

        // Find pure literals
        let mut pure_literals = Vec::new();

        for v in 0..self.num_vars {
            // Skip variables already fixed on the level-0 trail. Forced units
            // (original unit clauses and their cascaded propagations) live on
            // the trail, not in the clause DB, so `build_occurrences` does not
            // see them -- without this skip a literal whose only opposing
            // occurrence is a forced unit would look "pure", its clauses would
            // be deleted, and the residual could become satisfiable, flipping
            // an UNSAT formula to a false SAT.
            if assigned.get(v).copied().unwrap_or(false) {
                continue;
            }
            let var = Var(v as u32);
            let pos_lit = Lit::pos(var);
            let neg_lit = Lit::neg(var);

            let pos_occurs = !self.occurrences.get(pos_lit).is_empty();
            let neg_occurs = !self.occurrences.get(neg_lit).is_empty();

            if pos_occurs && !neg_occurs {
                pure_literals.push(pos_lit);
            } else if neg_occurs && !pos_occurs {
                pure_literals.push(neg_lit);
            }
        }

        // Remove clauses containing pure literals
        for lit in pure_literals {
            let mut removed_any = false;
            for &clause_id in self.occurrences.get(lit).iter() {
                if !self.removed_clauses.contains(&clause_id)
                    && let Some(clause) = clauses.get(clause_id)
                    && !clause.deleted
                    && !clause.learned
                {
                    clauses.mark_deleted_raw(clause_id);
                    self.removed_clauses.insert(clause_id);
                    eliminated += 1;
                    removed_any = true;
                }
            }
            // Record the pure literal so the caller can fix it to `true` in the
            // reconstructed model, keeping the deleted clauses satisfied.
            if removed_any {
                self.eliminated_pure_literals.push(lit);
            }
        }

        eliminated
    }

    /// Subsumption Elimination
    ///
    /// A clause C subsumes clause D if C ⊆ D (every literal in C is in D).
    /// If C subsumes D, then D can be removed.
    /// Returns the number of clauses eliminated.
    pub fn subsumption_elimination(&mut self, clauses: &mut ClauseDatabase) -> usize {
        let mut eliminated = 0;
        self.build_occurrences(clauses);

        let clause_ids: Vec<_> = (0..clauses.num_slots())
            .map(|i| ClauseId::new(i as u32))
            .collect();

        for i in 0..clause_ids.len() {
            let clause_id = clause_ids[i];

            if self.removed_clauses.contains(&clause_id) {
                continue;
            }

            let clause_lits: Vec<Lit> = if let Some(clause) = clauses.get(clause_id) {
                if clause.deleted || clause.learned {
                    continue;
                }
                clause.lits.to_vec()
            } else {
                continue;
            };

            // Check if this clause subsumes any other clause
            for &other_id in &clause_ids[(i + 1)..] {
                if self.removed_clauses.contains(&other_id) {
                    continue;
                }

                let other_lits: Vec<Lit> = if let Some(other_clause) = clauses.get(other_id) {
                    if other_clause.deleted || other_clause.learned {
                        continue;
                    }
                    other_clause.lits.to_vec()
                } else {
                    continue;
                };

                // Check if clause_lits ⊆ other_lits
                if clause_lits.iter().all(|lit| other_lits.contains(lit)) {
                    // clause subsumes other - remove other
                    clauses.mark_deleted_raw(other_id);
                    self.removed_clauses.insert(other_id);
                    eliminated += 1;
                }
            }
        }

        eliminated
    }

    /// Variable Elimination (Bounded Variable Elimination)
    ///
    /// Eliminate a variable by resolving all pairs of clauses containing v and ~v,
    /// but only if the number of resulting clauses is not too large.
    /// Returns the number of variables eliminated.
    pub fn variable_elimination(&mut self, clauses: &mut ClauseDatabase, limit: usize) -> usize {
        let mut eliminated = 0;
        self.build_occurrences(clauses);

        for v in 0..self.num_vars {
            let var = Var(v as u32);
            if self.eliminated.contains(&var) {
                continue;
            }

            let pos_lit = Lit::pos(var);
            let neg_lit = Lit::neg(var);

            let pos_clauses: Vec<_> = self.occurrences.get(pos_lit).to_vec();
            let neg_clauses: Vec<_> = self.occurrences.get(neg_lit).to_vec();

            // Bound check: only eliminate if cost is reasonable
            let resolvents = pos_clauses.len() * neg_clauses.len();
            let current = pos_clauses.len() + neg_clauses.len();

            if resolvents > limit || resolvents > current {
                continue;
            }

            // Generate all resolvents
            let mut new_clauses = Vec::new();

            for &pos_clause_id in &pos_clauses {
                for &neg_clause_id in &neg_clauses {
                    let pos_lits: Vec<Lit> = if let Some(c) = clauses.get(pos_clause_id) {
                        c.lits.to_vec()
                    } else {
                        continue;
                    };

                    let neg_lits: Vec<Lit> = if let Some(c) = clauses.get(neg_clause_id) {
                        c.lits.to_vec()
                    } else {
                        continue;
                    };

                    // Compute resolvent
                    let mut resolvent = Vec::new();

                    for &lit in pos_lits.iter() {
                        if lit != pos_lit {
                            resolvent.push(lit);
                        }
                    }

                    for &lit in neg_lits.iter() {
                        if lit != neg_lit && !resolvent.contains(&lit) {
                            resolvent.push(lit);
                        }
                    }

                    // Check if resolvent is tautology
                    if Self::is_tautology(&resolvent) {
                        continue;
                    }

                    new_clauses.push(resolvent);
                }
            }

            // Eliminate the variable
            self.eliminated.insert(var);
            eliminated += 1;

            // Remove old clauses
            for &clause_id in &pos_clauses {
                clauses.mark_deleted_raw(clause_id);
                self.removed_clauses.insert(clause_id);
            }

            for &clause_id in &neg_clauses {
                clauses.mark_deleted_raw(clause_id);
                self.removed_clauses.insert(clause_id);
            }

            // Add new clauses
            for resolvent in new_clauses {
                if !resolvent.is_empty() {
                    clauses.add_original(resolvent);
                }
            }
        }

        eliminated
    }

    /// Apply all preprocessing techniques
    ///
    /// Returns (clauses_eliminated, vars_eliminated)
    pub fn preprocess(
        &mut self,
        clauses: &mut ClauseDatabase,
        assigned: &[bool],
    ) -> (usize, usize) {
        let mut total_clauses = 0;
        let total_vars = 0;

        // Iteratively apply preprocessing until fixpoint
        loop {
            let mut changed = false;

            // Pure literal elimination
            let pure_elim = self.pure_literal_elimination(clauses, assigned);
            if pure_elim > 0 {
                total_clauses += pure_elim;
                changed = true;
            }

            // Subsumption elimination
            let subsumption = self.subsumption_elimination(clauses);
            if subsumption > 0 {
                total_clauses += subsumption;
                changed = true;
            }

            // Blocked clause elimination
            let bce = self.blocked_clause_elimination(clauses);
            if bce > 0 {
                total_clauses += bce;
                changed = true;
            }

            if !changed {
                break;
            }
        }

        (total_clauses, total_vars)
    }
}

#[cfg(test)]
mod tests;
