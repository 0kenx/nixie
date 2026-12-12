//! Theory Checking Framework
//!
//! Provides verification infrastructure for theory solver correctness:
//! - Conflict certification per theory
//! - Proof step validation
//! - Explanation checking
//! - Integration with DRAT/Alethe proof generation
//!
//! # Design
//!
//! Each theory provides a `TheoryChecker` implementation that can verify:
//! - Conflict clauses are valid (negation is T-unsatisfiable)
//! - Propagation explanations are correct
//! - Model assignments satisfy theory constraints
//!
//! # Example
//!
//! ```ignore
//! use nixie_theories::checking::{TheoryChecker, CheckResult};
//!
//! let checker = ArithChecker::new();
//! let result = checker.check_conflict(&literals, &explanation);
//! assert!(result.is_valid());
//! ```

mod arith;
mod array;
mod bv;
mod proof;
mod quant;

pub use array::ArrayChecker;
pub use bv::BvChecker;
pub use proof::{ProofChecker, ProofStep, ProofStepKind};

#[cfg(test)]
use crate::prelude::*;
use nixie_core::ast::TermId;

/// Result of checking a theory inference
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckResult {
    /// The inference is valid
    Valid,
    /// The inference is invalid with reason
    Invalid(String),
    /// Check could not be performed (missing information)
    Unknown(String),
}

impl CheckResult {
    /// Check if the result is valid
    pub fn is_valid(&self) -> bool {
        matches!(self, CheckResult::Valid)
    }

    /// Check if the result is invalid
    #[cfg(test)]
    pub(crate) fn is_invalid(&self) -> bool {
        matches!(self, CheckResult::Invalid(_))
    }

    /// Get error message if invalid
    pub fn error_message(&self) -> Option<&str> {
        match self {
            CheckResult::Invalid(msg) => Some(msg),
            CheckResult::Unknown(msg) => Some(msg),
            CheckResult::Valid => None,
        }
    }
}

/// A literal (signed term)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Literal {
    /// The term
    pub term: TermId,
    /// Is the literal positive (term = true) or negative (term = false)
    pub positive: bool,
}

impl Literal {
    /// Create a positive literal
    pub fn pos(term: TermId) -> Self {
        Self {
            term,
            positive: true,
        }
    }

    /// Create a negative literal
    pub fn neg(term: TermId) -> Self {
        Self {
            term,
            positive: false,
        }
    }

    /// Negate this literal
    pub fn negate(self) -> Self {
        Self {
            term: self.term,
            positive: !self.positive,
        }
    }
}

/// Whether a clause is a propositional tautology: it contains some literal and
/// its negation.
///
/// A conflict clause with a complementary pair is T-valid in every theory (the
/// conjunction of its negated literals is propositionally unsatisfiable), so
/// this is a sound theory-independent certificate. The converse does not hold:
/// most genuine theory conflicts are *not* tautologies and cannot be certified
/// from literal identities alone – those must be reported as `Unknown`.
#[cfg(test)]
pub(crate) fn clause_has_complementary_pair(clause: &[Literal]) -> bool {
    for (i, li) in clause.iter().enumerate() {
        for lj in &clause[i + 1..] {
            if li.term == lj.term && li.positive != lj.positive {
                return true;
            }
        }
    }
    false
}

/// Whether `explanation` structurally entails `literal`: either it already
/// contains the literal, or it is itself propositionally contradictory (and so
/// entails anything). This is a sound but incomplete entailment check.
#[cfg(test)]
pub(crate) fn explanation_entails(literal: Literal, explanation: &[Literal]) -> bool {
    explanation.contains(&literal) || clause_has_complementary_pair(explanation)
}

/// Trait for theory-specific checkers
#[cfg(test)]
pub(crate) trait TheoryChecker: Send + Sync {
    /// Name of the theory
    fn name(&self) -> &'static str;

    /// Check a conflict clause
    ///
    /// A conflict clause is valid if the conjunction of negated literals is
    /// T-unsatisfiable.
    fn check_conflict(&self, clause: &[Literal]) -> CheckResult;

    /// Check a propagation explanation
    ///
    /// Given that `explanation => literal`, verify this is correct.
    fn check_propagation(&self, literal: Literal, explanation: &[Literal]) -> CheckResult;

    /// Check that a model satisfies theory constraints
    fn check_model(&self, assignments: &[(TermId, bool)]) -> CheckResult;

    /// Get statistics
    fn stats(&self) -> CheckerStats;

    /// Reset statistics
    fn reset_stats(&mut self);
}

/// Statistics for theory checking
#[derive(Debug, Clone, Default)]
pub struct CheckerStats {
    /// Number of conflict checks
    pub conflict_checks: u64,
    /// Number of valid conflicts
    pub valid_conflicts: u64,
    /// Number of invalid conflicts
    pub invalid_conflicts: u64,
    /// Number of propagation checks
    pub propagation_checks: u64,
    /// Number of valid propagations
    pub valid_propagations: u64,
    /// Number of model checks
    pub model_checks: u64,
    /// Total checking time in microseconds
    pub check_time_us: u64,
}

impl CheckerStats {
    /// Merge statistics from another checker
    pub fn merge(&mut self, other: &CheckerStats) {
        self.conflict_checks += other.conflict_checks;
        self.valid_conflicts += other.valid_conflicts;
        self.invalid_conflicts += other.invalid_conflicts;
        self.propagation_checks += other.propagation_checks;
        self.valid_propagations += other.valid_propagations;
        self.model_checks += other.model_checks;
        self.check_time_us += other.check_time_us;
    }

    /// Validation success rate
    pub fn success_rate(&self) -> f64 {
        let total = self.conflict_checks + self.propagation_checks;
        if total == 0 {
            1.0
        } else {
            let valid = self.valid_conflicts + self.valid_propagations;
            valid as f64 / total as f64
        }
    }
}

/// Combined theory checker that dispatches to appropriate theory
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct CombinedChecker {
    /// Terms that belong to each theory
    theory_terms: crate::prelude::HashMap<TermId, TheoryKind>,
}

/// Kind of theory a term belongs to
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg(test)]
pub(crate) enum TheoryKind {
    /// Arithmetic (LIA/LRA)
    Arith,
}

#[cfg(test)]
impl CombinedChecker {
    /// Create a new combined checker
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            theory_terms: crate::prelude::HashMap::new(),
        }
    }

    /// Register a term with its theory
    #[cfg(test)]
    pub fn register_term(&mut self, term: TermId, kind: TheoryKind) {
        self.theory_terms.insert(term, kind);
    }

    /// Get the theory kind for a term
    #[cfg(test)]
    pub(crate) fn get_theory(&self, term: TermId) -> Option<TheoryKind> {
        self.theory_terms.get(&term).copied()
    }
}

#[cfg(test)]
impl Default for CombinedChecker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
