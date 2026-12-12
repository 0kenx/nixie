//! Probe system for goal analysis
//!
//! Probes are functions that analyze goals and return numeric values.
//! They are used to guide tactic selection based on goal properties.

use crate::ast::traversal::{
    TermVisitor, VisitorAction, collect_subterms, compute_depth, traverse,
};
use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;

use super::Goal;

/// A probe analyzes a goal and returns a numeric value.
///
/// Probes are used for adaptive tactic selection, allowing tactics
/// to be chosen based on goal properties.
pub trait Probe: Send + Sync {
    /// Get the name of this probe
    fn name(&self) -> &str;

    /// Evaluate the probe on a goal
    ///
    /// Returns a numeric value that can be used for comparison
    /// or conditional branching.
    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64;

    /// Get a description of this probe
    fn description(&self) -> &str {
        ""
    }
}

/// Probe that returns the number of assertions in a goal
#[derive(Debug, Default, Clone, Copy)]
pub struct SizeProbe;

impl Probe for SizeProbe {
    fn name(&self) -> &str {
        "size"
    }

    fn evaluate(&self, goal: &Goal, _manager: &TermManager) -> f64 {
        goal.assertions.len() as f64
    }

    fn description(&self) -> &str {
        "Returns the number of assertions in the goal"
    }
}

/// Probe that returns the total number of term nodes
#[derive(Debug, Default, Clone, Copy)]
pub struct NodeCountProbe;

impl Probe for NodeCountProbe {
    fn name(&self) -> &str {
        "num-exprs"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let mut total = 0;
        let mut seen = FxHashSet::default();

        for &assertion in &goal.assertions {
            let subterms = collect_subterms(assertion, manager);
            for term in subterms {
                if seen.insert(term) {
                    total += 1;
                }
            }
        }

        total as f64
    }

    fn description(&self) -> &str {
        "Returns the total number of unique term nodes"
    }
}

/// Probe that returns the maximum depth of any assertion
#[derive(Debug, Default, Clone, Copy)]
pub struct DepthProbe;

impl Probe for DepthProbe {
    fn name(&self) -> &str {
        "depth"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        goal.assertions
            .iter()
            .map(|&a| compute_depth(a, manager))
            .max()
            .unwrap_or(0) as f64
    }

    fn description(&self) -> &str {
        "Returns the maximum depth of any assertion"
    }
}

/// Probe that checks if the goal contains quantifiers
#[derive(Debug, Default, Clone, Copy)]
pub struct HasQuantifierProbe;

impl Probe for HasQuantifierProbe {
    fn name(&self) -> &str {
        "has-quantifiers"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        if super::quantifier::goal_has_quantifiers(goal, manager) {
            1.0
        } else {
            0.0
        }
    }

    fn description(&self) -> &str {
        "Returns 1.0 if the goal contains quantifiers, 0.0 otherwise"
    }
}

/// Probe that checks if all arithmetic is linear
#[derive(Debug, Default, Clone, Copy)]
pub struct IsLinearProbe;

impl IsLinearProbe {
    fn is_linear_term(term_id: TermId, manager: &TermManager) -> bool {
        struct LinearChecker {
            is_linear: bool,
        }

        impl TermVisitor for LinearChecker {
            fn visit_pre(&mut self, term_id: TermId, manager: &TermManager) -> VisitorAction {
                if let Some(term) = manager.get(term_id) {
                    match &term.kind {
                        // Multiplication is only linear if at least one operand is constant
                        TermKind::Mul(args) => {
                            let const_count = args
                                .iter()
                                .filter(|&&a| manager.get(a).map(|t| t.is_const()).unwrap_or(false))
                                .count();
                            // Need at least n-1 constants for n arguments to be linear
                            if const_count < args.len().saturating_sub(1) {
                                self.is_linear = false;
                                return VisitorAction::Stop;
                            }
                        }
                        // Division by non-constant is nonlinear
                        TermKind::Div(_, divisor)
                            if !manager.get(*divisor).is_some_and(|t| t.is_const()) =>
                        {
                            self.is_linear = false;
                            return VisitorAction::Stop;
                        }
                        // Mod by non-constant is nonlinear
                        TermKind::Mod(_, divisor)
                            if !manager.get(*divisor).is_some_and(|t| t.is_const()) =>
                        {
                            self.is_linear = false;
                            return VisitorAction::Stop;
                        }
                        _ => {}
                    }
                }
                VisitorAction::Continue
            }
        }

        let mut checker = LinearChecker { is_linear: true };
        let _ = traverse(term_id, manager, &mut checker);
        checker.is_linear
    }
}

impl Probe for IsLinearProbe {
    fn name(&self) -> &str {
        "is-linear"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let all_linear = goal
            .assertions
            .iter()
            .all(|&a| Self::is_linear_term(a, manager));
        if all_linear { 1.0 } else { 0.0 }
    }

    fn description(&self) -> &str {
        "Returns 1.0 if all arithmetic is linear, 0.0 otherwise"
    }
}

/// Probe that checks if the goal contains bit-vector operations
#[derive(Debug, Default, Clone, Copy)]
pub struct HasBitVectorProbe;

impl HasBitVectorProbe {
    fn has_bv(term_id: TermId, manager: &TermManager) -> bool {
        struct BvChecker {
            found: bool,
        }

        impl TermVisitor for BvChecker {
            fn visit_pre(&mut self, term_id: TermId, manager: &TermManager) -> VisitorAction {
                if let Some(term) = manager.get(term_id) {
                    let is_bv = matches!(
                        term.kind,
                        TermKind::BitVecConst { .. }
                            | TermKind::BvNot(_)
                            | TermKind::BvAnd(_, _)
                            | TermKind::BvOr(_, _)
                            | TermKind::BvXor(_, _)
                            | TermKind::BvAdd(_, _)
                            | TermKind::BvSub(_, _)
                            | TermKind::BvMul(_, _)
                            | TermKind::BvUdiv(_, _)
                            | TermKind::BvSdiv(_, _)
                            | TermKind::BvUrem(_, _)
                            | TermKind::BvSrem(_, _)
                            | TermKind::BvShl(_, _)
                            | TermKind::BvLshr(_, _)
                            | TermKind::BvAshr(_, _)
                            | TermKind::BvUlt(_, _)
                            | TermKind::BvUle(_, _)
                            | TermKind::BvSlt(_, _)
                            | TermKind::BvSle(_, _)
                            | TermKind::BvConcat(_, _)
                            | TermKind::BvExtract { .. }
                    );
                    if is_bv {
                        self.found = true;
                        return VisitorAction::Stop;
                    }
                }
                VisitorAction::Continue
            }
        }

        let mut checker = BvChecker { found: false };
        let _ = traverse(term_id, manager, &mut checker);
        checker.found
    }
}

impl Probe for HasBitVectorProbe {
    fn name(&self) -> &str {
        "has-bitvector"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let has_bv = goal.assertions.iter().any(|&a| Self::has_bv(a, manager));
        if has_bv { 1.0 } else { 0.0 }
    }

    fn description(&self) -> &str {
        "Returns 1.0 if the goal contains bit-vector operations, 0.0 otherwise"
    }
}

/// Probe that checks if the goal contains array operations
#[derive(Debug, Default, Clone, Copy)]
pub struct HasArrayProbe;

impl HasArrayProbe {
    fn has_array(term_id: TermId, manager: &TermManager) -> bool {
        struct ArrayChecker {
            found: bool,
        }

        impl TermVisitor for ArrayChecker {
            fn visit_pre(&mut self, term_id: TermId, manager: &TermManager) -> VisitorAction {
                if let Some(term) = manager.get(term_id) {
                    let is_array =
                        matches!(term.kind, TermKind::Select(_, _) | TermKind::Store(_, _, _));
                    if is_array {
                        self.found = true;
                        return VisitorAction::Stop;
                    }
                }
                VisitorAction::Continue
            }
        }

        let mut checker = ArrayChecker { found: false };
        let _ = traverse(term_id, manager, &mut checker);
        checker.found
    }
}

impl Probe for HasArrayProbe {
    fn name(&self) -> &str {
        "has-array"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let has_array = goal.assertions.iter().any(|&a| Self::has_array(a, manager));
        if has_array { 1.0 } else { 0.0 }
    }

    fn description(&self) -> &str {
        "Returns 1.0 if the goal contains array operations, 0.0 otherwise"
    }
}

/// Constant probe that always returns a fixed value
#[derive(Debug, Clone, Copy)]
#[cfg(test)]
pub(crate) struct ConstProbe {
    value: f64,
}

#[cfg(test)]
impl ConstProbe {
    /// Create a new constant probe
    #[must_use]
    #[cfg(test)]
    pub fn new(value: f64) -> Self {
        Self { value }
    }
}

#[cfg(test)]
impl Probe for ConstProbe {
    fn name(&self) -> &str {
        "const"
    }

    fn evaluate(&self, _goal: &Goal, _manager: &TermManager) -> f64 {
        self.value
    }

    fn description(&self) -> &str {
        "Returns a constant value"
    }
}

/// Comparison probe: returns 1.0 if p1 < p2, 0.0 otherwise
#[derive(Debug)]
pub struct LtProbe<P1: Probe, P2: Probe> {
    left: P1,
    right: P2,
}

impl<P1: Probe, P2: Probe> LtProbe<P1, P2> {
    /// Create a new less-than probe
    #[must_use]
    pub fn new(left: P1, right: P2) -> Self {
        Self { left, right }
    }
}

impl<P1: Probe, P2: Probe> Probe for LtProbe<P1, P2> {
    fn name(&self) -> &str {
        "lt"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        if self.left.evaluate(goal, manager) < self.right.evaluate(goal, manager) {
            1.0
        } else {
            0.0
        }
    }
}

/// And probe: returns 1.0 if both probes return non-zero
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct AndProbe<P1: Probe, P2: Probe> {
    left: P1,
    right: P2,
}

#[cfg(test)]
impl<P1: Probe, P2: Probe> AndProbe<P1, P2> {
    /// Create a new conjunction probe
    #[must_use]
    #[cfg(test)]
    pub fn new(left: P1, right: P2) -> Self {
        Self { left, right }
    }
}

#[cfg(test)]
impl<P1: Probe, P2: Probe> Probe for AndProbe<P1, P2> {
    fn name(&self) -> &str {
        "and"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let l = self.left.evaluate(goal, manager);
        if l == 0.0 {
            return 0.0;
        }
        let r = self.right.evaluate(goal, manager);
        if r == 0.0 {
            return 0.0;
        }
        1.0
    }
}

/// Or probe: returns 1.0 if either probe returns non-zero
#[derive(Debug)]
pub struct OrProbe<P1: Probe, P2: Probe> {
    left: P1,
    right: P2,
}

impl<P1: Probe, P2: Probe> OrProbe<P1, P2> {
    /// Create a new disjunction probe
    #[must_use]
    pub fn new(left: P1, right: P2) -> Self {
        Self { left, right }
    }
}

impl<P1: Probe, P2: Probe> Probe for OrProbe<P1, P2> {
    fn name(&self) -> &str {
        "or"
    }

    fn evaluate(&self, goal: &Goal, manager: &TermManager) -> f64 {
        let l = self.left.evaluate(goal, manager);
        if l != 0.0 {
            return 1.0;
        }
        let r = self.right.evaluate(goal, manager);
        if r != 0.0 {
            return 1.0;
        }
        0.0
    }
}

#[cfg(test)]
mod tests;
