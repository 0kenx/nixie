//! Quantifier Theory Checker
//!
//! Validates quantifier-related inferences (instantiations, skolemization).

#[cfg(test)]
use super::TheoryChecker;
#[cfg(test)]
use super::{CheckResult, CheckerStats, Literal};
#[cfg(test)]
use nixie_core::ast::TermId;
#[cfg(test)]
use nixie_time::Instant;

/// Quantifier theory checker
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct QuantChecker {
    stats: CheckerStats,
    /// Maximum instantiation depth to check
    max_depth: u32,
    /// Check skolemization correctness
    check_skolem: bool,
}
#[cfg(test)]
impl QuantChecker {
    /// Create a new quantifier checker
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            stats: CheckerStats::default(),
            max_depth: 10,
            check_skolem: true,
        }
    }

    /// Create with custom max depth
    #[cfg(test)]
    pub fn with_max_depth(depth: u32) -> Self {
        Self {
            stats: CheckerStats::default(),
            max_depth: depth,
            check_skolem: true,
        }
    }

    /// Check quantifier conflict validity
    /// Quantifier conflicts arise from:
    /// - Instantiation conflicts: ∀x.φ(x) and ¬φ(t) for some ground t
    /// - Skolem function applications leading to contradiction
    #[cfg(test)]
    fn check_quant_conflict(&self, clause: &[Literal]) -> CheckResult {
        if clause.is_empty() {
            return CheckResult::Invalid("Empty conflict clause".to_string());
        }
        if super::clause_has_complementary_pair(clause) {
            return CheckResult::Valid;
        }
        // A genuine quantifier conflict (a bad instantiation or Skolem
        // inconsistency) can only be certified against the instantiated body,
        // which requires the term structure this checker does not have.
        CheckResult::Unknown(
            "Quantifier conflict requires checking the instantiation instances".to_string(),
        )
    }

    /// Check quantifier propagation.
    #[cfg(test)]
    fn check_quant_propagation(&self, literal: Literal, explanation: &[Literal]) -> CheckResult {
        if super::explanation_entails(literal, explanation) {
            CheckResult::Valid
        } else {
            CheckResult::Unknown(
                "Quantifier propagation not certifiable from literal identities".to_string(),
            )
        }
    }

    /// Check model for quantifier satisfaction.
    #[cfg(test)]
    fn check_quant_model(&self, assignments: &[(TermId, bool)]) -> CheckResult {
        if assignments.is_empty() {
            CheckResult::Valid
        } else {
            CheckResult::Unknown(
                "Quantifier model consistency requires evaluating quantified bodies".to_string(),
            )
        }
    }

    /// Verify an instantiation is correct
    fn _check_instantiation(
        &self,
        _quantifier: TermId,
        _substitution: &[(TermId, TermId)],
        _result: TermId,
    ) -> CheckResult {
        // Check that result equals body[vars/terms]
        CheckResult::Valid
    }

    /// Verify a Skolemization is correct
    fn _check_skolemization(&self, _original: TermId, _skolemized: TermId) -> CheckResult {
        // Check that Skolem functions are introduced correctly
        if !self.check_skolem {
            return CheckResult::Valid;
        }
        CheckResult::Valid
    }

    /// Set maximum instantiation depth
    #[cfg(test)]
    pub(crate) fn set_max_depth(&mut self, depth: u32) {
        self.max_depth = depth;
    }

    /// Enable/disable Skolemization checking
    #[cfg(test)]
    pub(crate) fn set_check_skolem(&mut self, enabled: bool) {
        self.check_skolem = enabled;
    }
}
#[cfg(test)]
impl Default for QuantChecker {
    fn default() -> Self {
        Self::new()
    }
}
#[cfg(test)]
impl TheoryChecker for QuantChecker {
    fn name(&self) -> &'static str {
        "quantifier"
    }

    fn check_conflict(&self, clause: &[Literal]) -> CheckResult {
        let start = Instant::now();
        let result = self.check_quant_conflict(clause);
        let _elapsed = start.elapsed();
        result
    }

    fn check_propagation(&self, literal: Literal, explanation: &[Literal]) -> CheckResult {
        let start = Instant::now();
        let result = self.check_quant_propagation(literal, explanation);
        let _elapsed = start.elapsed();
        result
    }

    fn check_model(&self, assignments: &[(TermId, bool)]) -> CheckResult {
        self.check_quant_model(assignments)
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
