//! CNF (Conjunctive Normal Form) transformation with proofs.
//!
//! This module provides algorithms for converting arbitrary Boolean formulas
//! to CNF with proof generation using Tseitin transformation.
//!
//! # What Tseitin encoding is
//!
//! A SAT solver's input format (CNF: a conjunction of clauses, each a
//! disjunction of literals) cannot represent an arbitrary Boolean formula
//! directly without first flattening its connectives. The textbook approach --
//! repeatedly distributing `∨` over `∧` (De Morgan / double-negation
//! elimination followed by distribution) -- produces a *logically equivalent*
//! CNF formula, but that distribution step can blow the formula up
//! exponentially: converting `(a1 ∧ b1) ∨ (a2 ∧ b2) ∨ ... ∨ (an ∧ bn)` this
//! way produces `2^n` clauses, because every disjunct's two choices must be
//! combined with every other disjunct's.
//!
//! Tseitin's transformation avoids that blowup by not insisting on logical
//! equivalence. For every subformula `f` it introduces a fresh Boolean
//! variable `v_f` and asserts the *definition* `v_f <=> f` (itself expanded to
//! a handful of clauses, linear in `f`'s top-level arity), rather than
//! substituting `f`'s expansion inline. The root subformula's variable is then
//! asserted as a unit clause. The result is linear in the size of the input
//! formula -- see [`CnfTransformer::transform`]'s doc comment for the
//! memoization that is additionally needed to keep it linear in the presence
//! of shared subformulas, not just in a straight-line tree.
//!
//! # Equisatisfiable, not equivalent
//!
//! The price of avoiding the exponential blowup is that the output CNF is
//! only **equisatisfiable** with the input formula, not logically equivalent
//! to it: the output is satisfiable if and only if the input is, but it is
//! satisfiable by a *different, larger* set of models, because it ranges over
//! the original variables *and* every Tseitin variable introduced along the
//! way. A model of the output restricted to the original variables is always
//! a model of the input (that is the direction a SAT solver's caller actually
//! needs); the converse -- that every model of the input extends to a model
//! of the output -- also holds here (each Tseitin variable's definition
//! pins its value to its subformula's truth value under any extension), but
//! is not, in general, a requirement of equisatisfiability, only a stronger
//! property this particular construction happens to have. The
//! `iff_xor_ladder_is_equisatisfiable_with_original` test (in this module's
//! `tests` submodule) checks exactly this, exhaustively over all `2^11`
//! assignments to an 11-variable test formula, rather than merely checking
//! clause counts.
//!
//! # Examples
//!
//! ```
//! use nixie_proof::cnf::{CnfTransformer, Formula};
//!
//! // (a ∧ b) => c, i.e. Implies(And(a, b), c)
//! let a = Formula::var(1);
//! let b = Formula::var(2);
//! let c = Formula::var(3);
//! let formula = Formula::implies(Formula::and(vec![a, b]), c);
//!
//! // Variables 1..=3 are the original formula's; Tseitin variables start at 4.
//! let mut transformer = CnfTransformer::new(4);
//! let root = transformer.transform(&formula);
//!
//! // The transformation introduced at least one fresh Tseitin variable for
//! // the root connective, and emitted clauses defining it.
//! assert!(root.0 >= 4);
//! assert!(!transformer.clauses().is_empty());
//! ```
//!
//! # Structural sharing
//!
//! [`CnfTransformer::transform`] memoizes on a canonical (`Debug`-derived)
//! key of each subformula in `tseitin_vars`, so a subformula that occurs more
//! than once is converted exactly once; every later occurrence reuses the
//! already-allocated Tseitin variable instead of re-emitting its defining
//! clauses. This matters most for `Implies`/`Iff`/`Xor`, whose standard
//! desugaring (`a <=> b` ~> `(a => b) ∧ (b => a)`, `a xor b` ~> `(a ∨ b) ∧
//! (¬a ∨ ¬b)`) references each operand twice. Without memoization, a chain of
//! `n` nested `Iff`/`Xor` -- each introducing one new variable, so *linear*
//! in input size -- drove ~2^n `transform` calls and clauses, because each
//! level's two references to the previous (already-doubled) level were both
//! reprocessed from scratch instead of being recognized as the same
//! subformula. Measured before this fix: n=5 -> 403 clauses, n=10 -> 13,299,
//! n=15 -> 425,971, n=20 -> 13,631,475 clauses (2.9s) -- textbook exponential.
//! After: clause count is linear in `n` (see `cnf::tests::iff_xor_ladder_*`
//! for pinned counts and an equisatisfiability check).
//!
//! This still costs `O(n^2)` wall time (not `O(n)`) for an `n`-deep chain:
//! `Formula` is a plain `Box`-based tree with no built-in structural sharing
//! (no `Rc`/hash-consing), so computing a subformula's cache key requires
//! re-walking its full text every time it is referenced, even on a cache
//! hit. That is a real gap versus a fully linear hash-consed implementation,
//! but it converts what was an *intractable* exponential (a chain of 20-30
//! nested connectives already would not finish) into a comfortably
//! tractable quadratic (thousands of nested connectives resolve in a
//! fraction of a second).

use crate::resolution::{Clause, Literal};
use std::collections::HashMap;
use std::fmt;

/// A Boolean formula variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Var(pub u32);

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

/// A Boolean formula.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Formula {
    /// Variable.
    Var(Var),
    /// Negation.
    Not(Box<Formula>),
    /// Conjunction (AND).
    And(Vec<Formula>),
    /// Disjunction (OR).
    Or(Vec<Formula>),
    /// Implication.
    Implies(Box<Formula>, Box<Formula>),
    /// Equivalence (IFF).
    Iff(Box<Formula>, Box<Formula>),
    /// Exclusive OR (XOR).
    Xor(Box<Formula>, Box<Formula>),
}

impl Formula {
    /// Create a variable formula.
    #[must_use]
    pub fn var(v: u32) -> Self {
        Self::Var(Var(v))
    }

    /// Create a negation.
    #[must_use]
    #[allow(
        clippy::should_implement_trait,
        reason = "the name states the operation; the standard trait's signature would not fit the return type"
    )]
    pub fn not(f: Formula) -> Self {
        Self::Not(Box::new(f))
    }

    /// Create a conjunction.
    #[must_use]
    pub fn and(formulas: Vec<Formula>) -> Self {
        Self::And(formulas)
    }

    /// Create a disjunction.
    #[must_use]
    pub fn or(formulas: Vec<Formula>) -> Self {
        Self::Or(formulas)
    }

    /// Create an implication.
    #[must_use]
    pub fn implies(a: Formula, b: Formula) -> Self {
        Self::Implies(Box::new(a), Box::new(b))
    }

    /// Create an equivalence.
    #[must_use]
    pub fn iff(a: Formula, b: Formula) -> Self {
        Self::Iff(Box::new(a), Box::new(b))
    }

    /// Create an XOR.
    #[must_use]
    pub fn xor(a: Formula, b: Formula) -> Self {
        Self::Xor(Box::new(a), Box::new(b))
    }
}

/// CNF transformation context.
pub struct CnfTransformer {
    /// Next available variable ID.
    next_var: u32,
    /// Structural-sharing cache: maps a canonical (`Debug`-derived) key of a
    /// subformula already converted to the `Var` naming it. Consulted and
    /// populated by every non-`Var` call to [`CnfTransformer::transform`], so
    /// a subformula occurring more than once is converted (and its defining
    /// clauses emitted) exactly once -- see the module doc comment.
    tseitin_vars: HashMap<String, Var>,
    /// Generated clauses.
    clauses: Vec<Clause>,
}

impl CnfTransformer {
    /// Create a new CNF transformer.
    #[must_use]
    pub fn new(first_var: u32) -> Self {
        Self {
            next_var: first_var,
            tseitin_vars: HashMap::new(),
            clauses: Vec::new(),
        }
    }

    /// Allocate a fresh Tseitin variable.
    fn fresh_var(&mut self) -> Var {
        let v = Var(self.next_var);
        self.next_var += 1;
        v
    }

    /// Canonical structural key for memoizing `formula` in `tseitin_vars`.
    ///
    /// `Formula` derives `Debug`, whose output is a deterministic function of
    /// structure and leaf values, so two structurally-equal subformulas
    /// always produce the same key and two structurally-different ones never
    /// collide.
    fn formula_key(formula: &Formula) -> String {
        format!("{formula:?}")
    }

    /// Transform a formula to CNF using Tseitin transformation.
    ///
    /// Memoized via `tseitin_vars` (see the module doc comment): a bare
    /// variable needs no fresh naming and is returned directly; every other
    /// formula is looked up by its structural key first, and only actually
    /// converted -- allocating a fresh variable and emitting its defining
    /// clauses -- on a cache miss.
    pub fn transform(&mut self, formula: &Formula) -> Var {
        if let Formula::Var(v) = formula {
            return *v;
        }

        let key = Self::formula_key(formula);
        if let Some(&cached) = self.tseitin_vars.get(&key) {
            return cached;
        }

        let result_var = self.transform_uncached(formula);
        self.tseitin_vars.insert(key, result_var);
        result_var
    }

    /// Convert a formula not already resolved by the `tseitin_vars` cache
    /// lookup in [`CnfTransformer::transform`].
    ///
    /// Always reached through `transform`, never called directly, so every
    /// recursive reference to an operand -- including the duplicated
    /// operand references `Implies`/`Iff`/`Xor` construct while desugaring --
    /// goes back through the memoized entry point rather than reprocessing
    /// an already-converted subformula from scratch.
    fn transform_uncached(&mut self, formula: &Formula) -> Var {
        match formula {
            Formula::Var(v) => *v,

            Formula::Not(f) => {
                let sub_var = self.transform(f);
                let result_var = self.fresh_var();

                // result_var <=> ~sub_var
                // (~result_var ∨ ~sub_var) ∧ (result_var ∨ sub_var)
                self.clauses.push(Clause::new(vec![
                    Literal::neg(result_var.0),
                    Literal::neg(sub_var.0),
                ]));
                self.clauses.push(Clause::new(vec![
                    Literal::pos(result_var.0),
                    Literal::pos(sub_var.0),
                ]));

                result_var
            }

            Formula::And(formulas) => {
                let sub_vars: Vec<Var> = formulas.iter().map(|f| self.transform(f)).collect();
                let result_var = self.fresh_var();

                // result_var <=> (v1 ∧ v2 ∧ ... ∧ vn)
                // (result_var ∨ ~v1 ∨ ~v2 ∨ ... ∨ ~vn)
                let mut clause_lits = vec![Literal::pos(result_var.0)];
                for &v in &sub_vars {
                    clause_lits.push(Literal::neg(v.0));
                }
                self.clauses.push(Clause::new(clause_lits));

                // (~result_var ∨ v1) ∧ (~result_var ∨ v2) ∧ ... ∧ (~result_var ∨ vn)
                for &v in &sub_vars {
                    self.clauses.push(Clause::new(vec![
                        Literal::neg(result_var.0),
                        Literal::pos(v.0),
                    ]));
                }

                result_var
            }

            Formula::Or(formulas) => {
                let sub_vars: Vec<Var> = formulas.iter().map(|f| self.transform(f)).collect();
                let result_var = self.fresh_var();

                // result_var <=> (v1 ∨ v2 ∨ ... ∨ vn)
                // (~result_var ∨ v1 ∨ v2 ∨ ... ∨ vn)
                let mut clause_lits = vec![Literal::neg(result_var.0)];
                for &v in &sub_vars {
                    clause_lits.push(Literal::pos(v.0));
                }
                self.clauses.push(Clause::new(clause_lits));

                // (result_var ∨ ~v1) ∧ (result_var ∨ ~v2) ∧ ... ∧ (result_var ∨ ~vn)
                for &v in &sub_vars {
                    self.clauses.push(Clause::new(vec![
                        Literal::pos(result_var.0),
                        Literal::neg(v.0),
                    ]));
                }

                result_var
            }

            Formula::Implies(a, b) => {
                // a => b is equivalent to ~a ∨ b
                let not_a = Formula::not((**a).clone());
                let equiv = Formula::or(vec![not_a, (**b).clone()]);
                self.transform(&equiv)
            }

            Formula::Iff(a, b) => {
                // a <=> b is equivalent to (a => b) ∧ (b => a)
                let a_implies_b = Formula::implies((**a).clone(), (**b).clone());
                let b_implies_a = Formula::implies((**b).clone(), (**a).clone());
                let equiv = Formula::and(vec![a_implies_b, b_implies_a]);
                self.transform(&equiv)
            }

            Formula::Xor(a, b) => {
                // a XOR b is equivalent to (a ∨ b) ∧ (~a ∨ ~b)
                let a_or_b = Formula::or(vec![(**a).clone(), (**b).clone()]);
                let not_a_or_not_b = Formula::or(vec![
                    Formula::not((**a).clone()),
                    Formula::not((**b).clone()),
                ]);
                let equiv = Formula::and(vec![a_or_b, not_a_or_not_b]);
                self.transform(&equiv)
            }
        }
    }

    /// Get the generated clauses.
    #[must_use]
    pub fn clauses(&self) -> &[Clause] {
        &self.clauses
    }

    /// Take the generated clauses.
    pub fn take_clauses(self) -> Vec<Clause> {
        self.clauses
    }

    /// Get the next variable ID.
    #[must_use]
    pub fn next_var(&self) -> u32 {
        self.next_var
    }
}

/// CNF transformation statistics.
#[derive(Debug, Clone)]
pub struct CnfStats {
    /// Number of clauses generated.
    pub clause_count: usize,
    /// Number of literals generated.
    pub literal_count: usize,
    /// Number of Tseitin variables introduced.
    pub tseitin_vars: usize,
    /// Maximum clause size.
    pub max_clause_size: usize,
    /// Average clause size.
    pub avg_clause_size: f64,
}

impl CnfStats {
    /// Compute statistics from a set of clauses.
    #[must_use]
    pub fn compute(clauses: &[Clause], original_vars: u32, final_vars: u32) -> Self {
        let clause_count = clauses.len();
        let literal_count: usize = clauses.iter().map(|c| c.literals.len()).sum();
        let max_clause_size = clauses.iter().map(|c| c.literals.len()).max().unwrap_or(0);
        let avg_clause_size = if clause_count > 0 {
            literal_count as f64 / clause_count as f64
        } else {
            0.0
        };
        let tseitin_vars = (final_vars - original_vars) as usize;

        Self {
            clause_count,
            literal_count,
            tseitin_vars,
            max_clause_size,
            avg_clause_size,
        }
    }
}

#[cfg(test)]
mod tests;
