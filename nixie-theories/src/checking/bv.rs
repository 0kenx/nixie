//! Bitvector Theory Checker
//!
//! Validates bitvector theory inferences.

#[cfg(test)]
use super::CheckerStats;
#[cfg(test)]
use super::TheoryChecker;
#[cfg(test)]
use super::{CheckResult, Literal};
#[cfg(test)]
use nixie_core::ast::TermId;
#[cfg(test)]
use nixie_time::Instant;

/// Bitvector theory checker
#[derive(Debug)]
pub struct BvChecker {
    #[cfg(test)]
    stats: CheckerStats,
}

impl BvChecker {
    /// Create a new bitvector checker
    pub fn new() -> Self {
        Self {
            #[cfg(test)]
            stats: CheckerStats::default(),
        }
    }

    /// Check bitvector conflict validity.
    ///
    /// Certifies the sound theory-independent cases (empty clause is not a
    /// conflict, a propositional tautology is) from literal identities. A
    /// genuine bit-vector conflict must be certified by evaluating the
    /// bit-level semantics of the ground atoms, which needs the term structure
    /// this checker lacks, so it is reported as `Unknown` rather than `Valid`.
    #[cfg(test)]
    fn check_bv_conflict(&self, clause: &[Literal]) -> CheckResult {
        if clause.is_empty() {
            return CheckResult::Invalid("Empty conflict clause".to_string());
        }
        if super::clause_has_complementary_pair(clause) {
            return CheckResult::Valid;
        }
        CheckResult::Unknown(
            "Bit-vector conflict requires bit-level evaluation of the atoms".to_string(),
        )
    }

    /// Check bitvector propagation.
    #[cfg(test)]
    fn check_bv_propagation(&self, literal: Literal, explanation: &[Literal]) -> CheckResult {
        if super::explanation_entails(literal, explanation) {
            CheckResult::Valid
        } else {
            CheckResult::Unknown(
                "Bit-vector propagation not certifiable from literal identities".to_string(),
            )
        }
    }

    /// Check model for bitvector consistency.
    #[cfg(test)]
    fn check_bv_model(&self, assignments: &[(TermId, bool)]) -> CheckResult {
        if assignments.is_empty() {
            CheckResult::Valid
        } else {
            CheckResult::Unknown(
                "Bit-vector model consistency requires term evaluation".to_string(),
            )
        }
    }

    /// Evaluate a bitvector expression
    fn _eval_bv(&self, _val: u64, _width: u32) -> u64 {
        // Mask to width
        0
    }

    /// Check if two bitvector values are equal within width
    fn _bv_eq(&self, a: u64, b: u64, width: u32) -> bool {
        let mask = if width >= 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        };
        (a & mask) == (b & mask)
    }
}

impl Default for BvChecker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl TheoryChecker for BvChecker {
    fn name(&self) -> &'static str {
        "bitvector"
    }

    fn check_conflict(&self, clause: &[Literal]) -> CheckResult {
        let start = Instant::now();
        let result = self.check_bv_conflict(clause);
        let _elapsed = start.elapsed();
        result
    }

    fn check_propagation(&self, literal: Literal, explanation: &[Literal]) -> CheckResult {
        let start = Instant::now();
        let result = self.check_bv_propagation(literal, explanation);
        let _elapsed = start.elapsed();
        result
    }

    fn check_model(&self, assignments: &[(TermId, bool)]) -> CheckResult {
        self.check_bv_model(assignments)
    }

    fn stats(&self) -> CheckerStats {
        self.stats.clone()
    }

    fn reset_stats(&mut self) {
        self.stats = CheckerStats::default();
    }
}

#[cfg(test)]
mod tests;
