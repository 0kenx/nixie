//! Preprocessing for MaxSAT/MaxSMT problems.
//!
//! This module provides preprocessing techniques to simplify and improve
//! MaxSAT instances before solving:
//! - Soft clause simplification
//! - Hardening of high-weight clauses
//! - Duplicate detection and merging
//! - Unit propagation on soft clauses
//! - Subsumption checking
//!
//! Reference: Z3's `opt/opt_preprocess.cpp`

use crate::maxsat::{SoftClause, SoftId, Weight};
use nixie_sat::Lit;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

/// Statistics for preprocessing
#[derive(Debug, Clone, Default)]
pub struct PreprocessStats {
    /// Number of soft clauses removed
    pub clauses_removed: usize,
    /// Number of soft clauses merged
    pub clauses_merged: usize,
    /// Number of soft clauses hardened
    pub clauses_hardened: usize,
    /// Number of literals simplified
    pub literals_simplified: usize,
    /// Number of unit propagations performed
    pub unit_propagations: usize,
    /// Number of failed literals detected
    pub failed_literals: usize,
    /// Number of variables eliminated
    pub variables_eliminated: usize,
}

/// Configuration for preprocessing
#[derive(Debug, Clone)]
pub struct PreprocessConfig {
    /// Enable duplicate detection and merging
    pub merge_duplicates: bool,
    /// Enable hardening of high-weight clauses
    pub harden_high_weight: bool,
    /// Weight threshold for hardening (clauses with weight >= threshold become hard)
    pub harden_threshold: Option<Weight>,
    /// Enable subsumption checking
    pub subsumption: bool,
    /// Enable soft clause simplification
    pub simplify: bool,
    /// Enable unit propagation on soft clauses
    pub unit_propagation: bool,
    /// Enable failed literal detection (more expensive but effective)
    pub failed_literal_detection: bool,
    /// Enable bounded variable elimination (eliminate variables with few occurrences).
    ///
    /// Resolution-based BVE is only sound for *hard* (satisfiability-preserving)
    /// clauses: resolving weighted soft clauses as if they were hard does not
    /// preserve the MaxSAT optimum (e.g. soft `(x)w1, (¬x)w1, (¬x)w1` has
    /// optimum cost 1, but naive resolution forces cost 2). It is therefore
    /// **disabled by default**, and even when enabled the implementation only
    /// eliminates variables all of whose occurrences are infinite-weight
    /// (effectively hard) clauses. See `Preprocessor::bounded_variable_elimination`.
    pub bounded_variable_elimination: bool,
    /// Maximum clause size for BVE resolution
    pub bve_clause_limit: usize,
    /// Maximum number of occurrences for a variable to be eliminated
    pub bve_occurrence_limit: usize,
}

impl Default for PreprocessConfig {
    fn default() -> Self {
        Self {
            merge_duplicates: true,
            harden_high_weight: true,
            harden_threshold: None,
            subsumption: true,
            simplify: true,
            unit_propagation: true,
            failed_literal_detection: false, // Expensive, disabled by default
            // Resolving weighted soft clauses as if hard does not preserve the
            // MaxSAT optimum, so BVE is off by default (see the field docs).
            bounded_variable_elimination: false,
            bve_clause_limit: 100,    // Don't create clauses larger than this
            bve_occurrence_limit: 10, // Only eliminate vars with <= this many occurrences
        }
    }
}

/// Preprocessor for MaxSAT problems
#[derive(Debug)]
pub struct Preprocessor {
    /// Configuration
    config: PreprocessConfig,
    /// Statistics
    stats: PreprocessStats,
}

impl Preprocessor {
    /// Create a new preprocessor
    pub fn new() -> Self {
        Self::with_config(PreprocessConfig::default())
    }

    /// Create a new preprocessor with configuration
    pub fn with_config(config: PreprocessConfig) -> Self {
        Self {
            config,
            stats: PreprocessStats::default(),
        }
    }

    /// Get statistics
    pub fn stats(&self) -> &PreprocessStats {
        &self.stats
    }

    /// Preprocess soft clauses
    ///
    /// Returns (preprocessed_soft_clauses, hard_clauses_to_add)
    pub fn preprocess(
        &mut self,
        soft_clauses: &[SoftClause],
    ) -> (Vec<SoftClause>, Vec<SmallVec<[Lit; 4]>>) {
        let mut soft = soft_clauses.to_vec();
        let mut hard = Vec::new();

        // Step 1: Remove tautologies and empty clauses
        if self.config.simplify {
            soft = self.remove_tautologies(soft);
        }

        // Step 2: Merge duplicate clauses
        if self.config.merge_duplicates {
            soft = self.merge_duplicates(soft);
        }

        // Step 3: Harden high-weight clauses
        if self.config.harden_high_weight {
            let (remaining_soft, hardened) = self.harden_high_weight(soft);
            soft = remaining_soft;
            hard.extend(hardened);
        }

        // Step 4: Subsumption
        if self.config.subsumption {
            soft = self.remove_subsumed(soft);
        }

        // Step 5: Unit propagation on soft clauses
        if self.config.unit_propagation {
            soft = self.unit_propagation(soft, &hard);
        }

        // Step 6: Failed literal detection (expensive but effective)
        if self.config.failed_literal_detection {
            soft = self.failed_literal_detection(soft, &mut hard);
        }

        // Step 7: Bounded variable elimination
        if self.config.bounded_variable_elimination {
            soft = self.bounded_variable_elimination(soft);
        }

        (soft, hard)
    }

    /// Remove tautologies (clauses containing both x and ~x)
    fn remove_tautologies(&mut self, soft_clauses: Vec<SoftClause>) -> Vec<SoftClause> {
        let mut result = Vec::new();

        for clause in soft_clauses {
            if self.is_tautology(&clause.lits) {
                self.stats.clauses_removed += 1;
                continue;
            }

            // Remove duplicate literals
            let simplified = self.simplify_clause(&clause);
            if simplified.lits.is_empty() {
                // Empty clause - remove it (unsatisfiable)
                self.stats.clauses_removed += 1;
                continue;
            }

            result.push(simplified);
        }

        result
    }

    /// Check if a clause is a tautology
    fn is_tautology(&self, lits: &[Lit]) -> bool {
        let mut seen_pos = FxHashSet::default();
        let mut seen_neg = FxHashSet::default();

        for &lit in lits {
            let var = lit.var();
            if lit.sign() {
                if seen_pos.contains(&var) {
                    return true; // Contains both x and ~x
                }
                seen_neg.insert(var);
            } else {
                if seen_neg.contains(&var) {
                    return true; // Contains both x and ~x
                }
                seen_pos.insert(var);
            }
        }

        false
    }

    /// Simplify a clause by removing duplicate literals
    fn simplify_clause(&mut self, clause: &SoftClause) -> SoftClause {
        let mut seen = FxHashSet::default();
        let mut simplified_lits: SmallVec<[Lit; 4]> = SmallVec::new();
        let original_len = clause.lits.len();

        for &lit in &clause.lits {
            if seen.insert(lit) {
                simplified_lits.push(lit);
            }
        }

        if simplified_lits.len() < original_len {
            self.stats.literals_simplified += original_len - simplified_lits.len();
        }

        let mut new_clause = SoftClause::new(clause.id, simplified_lits, clause.weight.clone());
        new_clause.relax_var = clause.relax_var;
        new_clause
    }

    /// Merge duplicate soft clauses (same literals, combine weights)
    fn merge_duplicates(&mut self, soft_clauses: Vec<SoftClause>) -> Vec<SoftClause> {
        let mut clause_map: FxHashMap<Vec<Lit>, (SoftId, Weight)> = FxHashMap::default();

        for clause in soft_clauses {
            // Normalize: sort literals for comparison
            let mut normalized = clause.lits.to_vec();
            normalized.sort_unstable_by_key(|lit| (lit.var().0, lit.sign()));

            if let Some((_, weight)) = clause_map.get_mut(&normalized) {
                // Merge weights
                *weight = weight.add(&clause.weight);
                self.stats.clauses_merged += 1;
            } else {
                clause_map.insert(normalized, (clause.id, clause.weight.clone()));
            }
        }

        // Convert back to soft clauses
        clause_map
            .into_iter()
            .map(|(lits, (id, weight))| SoftClause::new(id, lits, weight))
            .collect()
    }

    /// Harden high-weight soft clauses (convert to hard constraints)
    fn harden_high_weight(
        &mut self,
        soft_clauses: Vec<SoftClause>,
    ) -> (Vec<SoftClause>, Vec<SmallVec<[Lit; 4]>>) {
        let mut soft = Vec::new();
        let mut hard = Vec::new();

        for clause in soft_clauses {
            let should_harden = if let Some(threshold) = &self.config.harden_threshold {
                clause.weight >= *threshold
            } else {
                clause.weight.is_infinite()
            };

            if should_harden {
                // Convert to hard clause
                hard.push(clause.lits.clone());
                self.stats.clauses_hardened += 1;
            } else {
                soft.push(clause);
            }
        }

        (soft, hard)
    }

    /// Remove subsumed clauses
    ///
    /// A clause C1 subsumes C2 if C1 ⊆ C2 and weight(C1) >= weight(C2)
    fn remove_subsumed(&mut self, soft_clauses: Vec<SoftClause>) -> Vec<SoftClause> {
        let mut result = Vec::new();
        let n = soft_clauses.len();

        for i in 0..n {
            let clause_i = &soft_clauses[i];
            let mut subsumed = false;

            for (j, clause_j) in soft_clauses.iter().enumerate().take(n) {
                if i == j {
                    continue;
                }

                // Check if clause_j subsumes clause_i
                if self.subsumes(&clause_j.lits, &clause_i.lits)
                    && clause_j.weight >= clause_i.weight
                {
                    subsumed = true;
                    break;
                }
            }

            if !subsumed {
                result.push(clause_i.clone());
            } else {
                self.stats.clauses_removed += 1;
            }
        }

        result
    }

    /// Check if clause_a subsumes clause_b (clause_a ⊆ clause_b)
    fn subsumes(&self, clause_a: &[Lit], clause_b: &[Lit]) -> bool {
        if clause_a.len() > clause_b.len() {
            return false;
        }

        let set_b: FxHashSet<Lit> = clause_b.iter().copied().collect();

        clause_a.iter().all(|lit| set_b.contains(lit))
    }

    /// Unit propagation using genuinely HARD unit clauses only.
    ///
    /// A soft clause that happens to have a single literal is *not* a fact:
    /// it need not hold in the optimal solution (e.g. soft `(x)` weight 1
    /// competing against soft `(¬x)` weight 5 – the optimum violates the
    /// weight-1 clause, it does not force `x`). Treating such soft units as
    /// facts and using them to delete or truncate other soft clauses
    /// silently discards weight and corrupts the optimum.
    ///
    /// Only clauses that are unconditionally true – the HARD unit clauses
    /// already produced earlier in this preprocessing pass (e.g. by
    /// [`Self::harden_high_weight`]) – may be used as propagation facts:
    /// - A soft clause containing a hard-true literal is always satisfied
    ///   regardless of the solution, so it can be dropped outright (it
    ///   never contributes to the cost).
    /// - A soft clause containing the negation of a hard-true literal can
    ///   never be satisfied through that literal, so the literal can be
    ///   struck from it. If this empties the clause entirely, the clause is
    ///   violated in *every* solution; it is kept (with no literals) rather
    ///   than dropped, so the core-guided solver still accounts for its
    ///   weight instead of the cost silently vanishing.
    ///
    /// Weight-aware handling of conflicts between two *soft* unit clauses
    /// is intentionally left to the exact weighted core-guided MaxSAT
    /// algorithm (see `maxsat::algorithms::MaxSatSolver`), which reasons
    /// about such trade-offs precisely rather than approximating them here.
    fn unit_propagation(
        &mut self,
        soft_clauses: Vec<SoftClause>,
        hard: &[SmallVec<[Lit; 4]>],
    ) -> Vec<SoftClause> {
        let hard_units: Vec<Lit> = hard
            .iter()
            .filter(|c| c.len() == 1)
            .filter_map(|c| c.first().copied())
            .collect();

        if hard_units.is_empty() {
            return soft_clauses;
        }

        let mut result = soft_clauses;
        for unit_lit in hard_units {
            let neg_unit = unit_lit.negate();
            let mut new_result = Vec::with_capacity(result.len());

            for clause in result {
                if clause.lits.contains(&unit_lit) {
                    // Forced satisfied by a hard fact - always true, so it
                    // never contributes to the cost; drop it.
                    self.stats.clauses_removed += 1;
                    continue;
                }

                if clause.lits.contains(&neg_unit) {
                    let new_lits: SmallVec<[Lit; 4]> = clause
                        .lits
                        .iter()
                        .copied()
                        .filter(|&lit| lit != neg_unit)
                        .collect();

                    let mut new_clause = SoftClause::new(clause.id, new_lits, clause.weight);
                    new_clause.relax_var = clause.relax_var;
                    self.stats.unit_propagations += 1;
                    new_result.push(new_clause);
                } else {
                    new_result.push(clause);
                }
            }

            result = new_result;
        }

        result
    }

    /// Failed literal detection
    ///
    /// For each literal, try to propagate it. If it leads to a contradiction,
    /// the literal is "failed" and its negation can be added as a unit clause.
    ///
    /// This is more expensive but can be very effective for preprocessing.
    fn failed_literal_detection(
        &mut self,
        soft_clauses: Vec<SoftClause>,
        hard: &mut Vec<SmallVec<[Lit; 4]>>,
    ) -> Vec<SoftClause> {
        let mut result = soft_clauses;

        // Collect all literals from soft clauses
        let mut all_lits = FxHashSet::default();
        for clause in &result {
            for &lit in &clause.lits {
                all_lits.insert(lit);
            }
        }

        let lits_vec: Vec<Lit> = all_lits.into_iter().collect();

        // Try each literal
        for &lit in &lits_vec {
            // Simulate propagating this literal
            let mut assignment = FxHashMap::default();
            assignment.insert(lit.var(), !lit.sign());

            // Check if this leads to a conflict
            let mut has_conflict = false;
            let mut unit_queue = vec![lit];
            let mut queue_idx = 0;

            while queue_idx < unit_queue.len() {
                let _current_lit = unit_queue[queue_idx];
                queue_idx += 1;

                // Check all clauses for conflicts or new units
                for clause in &result {
                    let mut unassigned_count = 0;
                    let mut unassigned_lit = None;
                    let mut satisfied = false;

                    for &clause_lit in &clause.lits {
                        let var = clause_lit.var();
                        if let Some(&val) = assignment.get(&var) {
                            if val != clause_lit.sign() {
                                // This literal is true - clause is satisfied
                                satisfied = true;
                                break;
                            }
                            // Otherwise, this literal is false - continue checking
                        } else {
                            unassigned_count += 1;
                            unassigned_lit = Some(clause_lit);
                        }
                    }

                    if !satisfied {
                        if unassigned_count == 0 {
                            // All literals are false - conflict!
                            has_conflict = true;
                            break;
                        } else if unassigned_count == 1 {
                            // Unit clause - propagate
                            if let Some(new_unit) = unassigned_lit
                                && let std::collections::hash_map::Entry::Vacant(e) =
                                    assignment.entry(new_unit.var())
                            {
                                e.insert(!new_unit.sign());
                                unit_queue.push(new_unit);
                            }
                        }
                    }
                }

                if has_conflict {
                    break;
                }
            }

            // If we found a conflict, the literal is failed
            if has_conflict {
                // Add the negation as a hard clause
                hard.push(SmallVec::from_slice(&[lit.negate()]));
                self.stats.failed_literals += 1;

                // Simplify soft clauses with this information
                let mut new_result = Vec::new();
                for clause in result {
                    if clause.lits.contains(&lit) {
                        // Clause is satisfied by the negation of failed literal
                        continue;
                    }

                    let new_lits: SmallVec<[Lit; 4]> =
                        clause.lits.iter().copied().filter(|&l| l != lit).collect();

                    if !new_lits.is_empty() {
                        let mut new_clause = SoftClause::new(clause.id, new_lits, clause.weight);
                        new_clause.relax_var = clause.relax_var;
                        new_result.push(new_clause);
                    }
                }
                result = new_result;
            }
        }

        result
    }

    /// Bounded Variable Elimination (BVE)
    ///
    /// Eliminate variables that occur in few clauses by resolution.
    /// For a variable x, if it occurs in m positive and n negative clauses,
    /// we can eliminate it by adding m*n resolvents (excluding tautologies).
    ///
    /// This is only beneficial if the number of resolvents is less than m+n,
    /// and if the resolvents are not too large.
    ///
    /// # Soundness
    ///
    /// Resolution-based BVE preserves *satisfiability* but **not** the weighted
    /// MaxSAT optimum: replacing two soft clauses by their resolvent silently
    /// changes which constraints are sacrificed. To stay sound, this
    /// implementation only eliminates a variable when *every* clause mentioning
    /// it has infinite weight (i.e. is effectively a hard constraint); such
    /// clauses must all be satisfied, so ordinary resolution is valid for them.
    /// Finite-weight soft clauses are never resolved as if they were hard.
    ///
    /// Reference: SatELite preprocessing (Eén & Biere, 2005)
    fn bounded_variable_elimination(&mut self, soft_clauses: Vec<SoftClause>) -> Vec<SoftClause> {
        use nixie_sat::Var;

        let mut result = soft_clauses;

        // Count occurrences of each variable
        let mut var_pos_clauses: FxHashMap<Var, Vec<usize>> = FxHashMap::default();
        let mut var_neg_clauses: FxHashMap<Var, Vec<usize>> = FxHashMap::default();

        for (idx, clause) in result.iter().enumerate() {
            for &lit in &clause.lits {
                let var = lit.var();
                if lit.sign() {
                    var_neg_clauses.entry(var).or_default().push(idx);
                } else {
                    var_pos_clauses.entry(var).or_default().push(idx);
                }
            }
        }

        // Find variables to eliminate
        let mut vars_to_eliminate = Vec::new();

        for (&var, pos_indices) in &var_pos_clauses {
            let neg_indices = var_neg_clauses.get(&var);

            if let Some(neg_indices) = neg_indices {
                let pos_count = pos_indices.len();
                let neg_count = neg_indices.len();

                // Soundness guard: only resolve a variable whose every
                // occurrence is an infinite-weight (effectively hard) clause.
                // Resolving finite-weight soft clauses as if they were hard
                // does not preserve the MaxSAT optimum.
                let all_hard = pos_indices
                    .iter()
                    .chain(neg_indices.iter())
                    .all(|&i| result[i].weight.is_infinite());
                if !all_hard {
                    continue;
                }

                // Only eliminate if occurrences are within limit
                if pos_count + neg_count <= self.config.bve_occurrence_limit {
                    // Check if resolution would be beneficial
                    let num_resolvents = pos_count * neg_count;

                    // Only eliminate if we reduce the number of clauses
                    if num_resolvents < pos_count + neg_count {
                        // Check resolvent sizes
                        let mut all_small_enough = true;
                        for &pos_idx in pos_indices {
                            for &neg_idx in neg_indices {
                                let pos_clause = &result[pos_idx];
                                let neg_clause = &result[neg_idx];

                                // Resolvent size = |pos| + |neg| - 2 (removing the resolved literal)
                                let resolvent_size =
                                    pos_clause.lits.len() + neg_clause.lits.len() - 2;

                                if resolvent_size > self.config.bve_clause_limit {
                                    all_small_enough = false;
                                    break;
                                }
                            }
                            if !all_small_enough {
                                break;
                            }
                        }

                        if all_small_enough {
                            vars_to_eliminate.push(var);
                        }
                    }
                }
            }
        }

        // Eliminate variables
        for var in vars_to_eliminate {
            // Both maps are guaranteed to have an entry for `var` here: it was
            // only pushed onto `vars_to_eliminate` above after a successful
            // lookup in both `var_pos_clauses` and `var_neg_clauses`. Still,
            // fall back to leaving the variable un-eliminated (rather than
            // panicking) if that invariant is ever violated by a future edit.
            let (Some(pos_indices), Some(neg_indices)) =
                (var_pos_clauses.get(&var), var_neg_clauses.get(&var))
            else {
                continue;
            };

            let mut new_clauses = Vec::new();

            // Perform resolution for each pair
            for &pos_idx in pos_indices {
                for &neg_idx in neg_indices {
                    if let Some(resolvent) = self.resolve(&result[pos_idx], &result[neg_idx], var) {
                        new_clauses.push(resolvent);
                    }
                }
            }

            // Mark clauses containing var for removal
            let mut indices_to_remove: FxHashSet<usize> = FxHashSet::default();
            indices_to_remove.extend(pos_indices);
            indices_to_remove.extend(neg_indices);

            // Remove old clauses and add new ones
            let mut filtered = Vec::new();
            for (idx, clause) in result.into_iter().enumerate() {
                if !indices_to_remove.contains(&idx) {
                    filtered.push(clause);
                }
            }
            filtered.extend(new_clauses);
            result = filtered;

            self.stats.variables_eliminated += 1;

            // Rebuild occurrence lists for next iteration
            var_pos_clauses.clear();
            var_neg_clauses.clear();

            for (idx, clause) in result.iter().enumerate() {
                for &lit in &clause.lits {
                    let v = lit.var();
                    if lit.sign() {
                        var_neg_clauses.entry(v).or_default().push(idx);
                    } else {
                        var_pos_clauses.entry(v).or_default().push(idx);
                    }
                }
            }
        }

        result
    }

    /// Resolve two clauses on a given variable
    ///
    /// Returns None if the resolvent is a tautology
    fn resolve(
        &self,
        pos_clause: &SoftClause,
        neg_clause: &SoftClause,
        var: nixie_sat::Var,
    ) -> Option<SoftClause> {
        use nixie_sat::Lit;

        // Build resolvent by combining literals from both clauses, excluding var
        let mut resolvent_lits: SmallVec<[Lit; 4]> = SmallVec::new();
        let mut seen = FxHashSet::default();

        // Add literals from positive clause
        for &lit in &pos_clause.lits {
            if lit.var() != var && seen.insert(lit) {
                resolvent_lits.push(lit);
            }
        }

        // Add literals from negative clause
        for &lit in &neg_clause.lits {
            if lit.var() != var {
                // Check for complementary literal (tautology)
                if seen.contains(&lit.negate()) {
                    return None; // Tautology
                }
                if seen.insert(lit) {
                    resolvent_lits.push(lit);
                }
            }
        }

        // Use minimum weight
        let weight = if pos_clause.weight <= neg_clause.weight {
            pos_clause.weight.clone()
        } else {
            neg_clause.weight.clone()
        };

        // Create new clause with combined ID (use the smaller one)
        let id = if pos_clause.id.0 < neg_clause.id.0 {
            pos_clause.id
        } else {
            neg_clause.id
        };

        Some(SoftClause::new(id, resolvent_lits, weight))
    }

    /// Reset statistics
    pub fn reset_stats(&mut self) {
        self.stats = PreprocessStats::default();
    }
}

impl Default for Preprocessor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
