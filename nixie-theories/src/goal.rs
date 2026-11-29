//! The asserted goal as a theory's ground passes read it.
//!
//! A theory has two kinds of code: the solver the search drives through
//! [`Theory`](crate::Theory), and the passes that read the whole asserted
//! goal – the definite-conflict scans that run before the search, the
//! concrete-model finders that run instead of it. The second kind needs the
//! assertion roots and the term manager and nothing else of the
//! orchestrator, so it lives here, beside its theory, as methods on a view
//! the orchestrator hands out (ADR 0030). A pass that needs more than the
//! assertions takes it as a field of its own view ([`FpGoal`]'s cache), so
//! what a pass may read is what its view names.

use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId};

/// The assertion roots of the goal, read-only.
///
/// Every method on it is a function of the roots and the `TermManager`
/// passed in: it reads no solver state and leaves none behind.
#[derive(Debug, Clone, Copy)]
pub struct Goal<'a> {
    /// The asserted formulas, in assertion order.
    pub assertions: &'a [TermId],
}

impl<'a> Goal<'a> {
    /// A view of `assertions`.
    #[must_use]
    pub fn new(assertions: &'a [TermId]) -> Self {
        Self { assertions }
    }
}

/// The goal with the floating-point scan's per-assertion cache.
///
/// The cache is keyed by assertion term and owned by the orchestrator,
/// which clears it when the assertion stack moves.
#[derive(Debug)]
pub struct FpGoal<'a> {
    /// The asserted formulas, in assertion order.
    pub assertions: &'a [TermId],
    /// The collected constraint data of each assertion already scanned.
    pub fp_constraint_cache: &'a mut FxHashMap<TermId, FpConstraintData>,
}

/// Cached FP constraint data for a single assertion term.
#[derive(Debug, Clone)]
pub struct FpConstraintData {
    /// `(result, lhs, rhs, atom, rm)` of each asserted `fp.add` equation.
    pub additions: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    /// `(result, lhs, rhs, atom, rm)` of each asserted `fp.div` equation.
    pub divisions: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    /// `(result, lhs, rhs, atom, rm)` of each asserted `fp.mul` equation.
    pub multiplications: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    /// `(lhs, rhs, strict)` of each asserted ordering.
    pub comparisons: Vec<(TermId, TermId, bool)>,
    /// Asserted equalities between floating-point terms.
    pub equalities: Vec<(TermId, TermId)>,
    /// The value of each term asserted equal to a literal.
    pub literals: FxHashMap<TermId, f64>,
    /// The result term of each `(lhs, rhs, rm)` addition.
    pub rounding_add_results: FxHashMap<(TermId, TermId, RoundingMode), TermId>,
    /// Terms asserted `fp.isZero`.
    pub is_zero: FxHashSet<TermId>,
    /// Terms asserted `fp.isPositive`.
    pub is_positive: FxHashSet<TermId>,
    /// Terms asserted `fp.isNegative`.
    pub is_negative: FxHashSet<TermId>,
    /// Terms asserted not `fp.isNaN`.
    pub not_nan: FxHashSet<TermId>,
    /// Asserted `fp.gt` pairs.
    pub gt_comparisons: Vec<(TermId, TermId)>,
    /// Asserted `fp.lt` pairs.
    pub lt_comparisons: Vec<(TermId, TermId)>,
    /// `(source, eb, sb, result)` of each asserted format conversion.
    pub conversions: Vec<(TermId, u32, u32, TermId)>,
    /// `(source, eb, sb, result)` of each asserted conversion from a real.
    pub real_to_fp_conversions: Vec<(TermId, u32, u32, TermId)>,
    /// `(result, lhs, rhs)` of each asserted `fp.sub` equation.
    pub subtractions: Vec<(TermId, TermId, TermId)>,
}

impl FpConstraintData {
    /// No facts.
    #[must_use]
    pub fn new() -> Self {
        Self {
            additions: Vec::new(),
            divisions: Vec::new(),
            multiplications: Vec::new(),
            comparisons: Vec::new(),
            equalities: Vec::new(),
            literals: FxHashMap::default(),
            rounding_add_results: FxHashMap::default(),
            is_zero: FxHashSet::default(),
            is_positive: FxHashSet::default(),
            is_negative: FxHashSet::default(),
            not_nan: FxHashSet::default(),
            gt_comparisons: Vec::new(),
            lt_comparisons: Vec::new(),
            conversions: Vec::new(),
            real_to_fp_conversions: Vec::new(),
            subtractions: Vec::new(),
        }
    }

    /// Add `other`'s facts to these.
    pub fn merge(&mut self, other: &FpConstraintData) {
        self.additions.extend_from_slice(&other.additions);
        self.divisions.extend_from_slice(&other.divisions);
        self.multiplications
            .extend_from_slice(&other.multiplications);
        self.comparisons.extend_from_slice(&other.comparisons);
        self.equalities.extend_from_slice(&other.equalities);
        for (&k, &v) in &other.literals {
            self.literals.insert(k, v);
        }
        for (&k, &v) in &other.rounding_add_results {
            self.rounding_add_results.insert(k, v);
        }
        self.is_zero.extend(other.is_zero.iter().copied());
        self.is_positive.extend(other.is_positive.iter().copied());
        self.is_negative.extend(other.is_negative.iter().copied());
        self.not_nan.extend(other.not_nan.iter().copied());
        self.gt_comparisons.extend_from_slice(&other.gt_comparisons);
        self.lt_comparisons.extend_from_slice(&other.lt_comparisons);
        self.conversions.extend_from_slice(&other.conversions);
        self.real_to_fp_conversions
            .extend_from_slice(&other.real_to_fp_conversions);
        self.subtractions.extend_from_slice(&other.subtractions);
    }
}

impl Default for FpConstraintData {
    fn default() -> Self {
        Self::new()
    }
}
