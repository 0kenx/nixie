//! The asserted goal and write channels between the orchestrator and a
//! theory's passes (ADR 0030).
//!
//! A theory has two kinds of code: the solver the search drives through
//! [`Theory`](crate::Theory), and the passes that operate on the whole
//! asserted goal – the definite-conflict scans, the ground axiom passes, the
//! model-synthesis passes and the whole-goal dispatches. The orchestrator
//! hands out read views ([`Goal`], [`FpGoal`]) and write channels
//! ([`LemmaSink`], [`ModelSink`]) from one file (`solver::goal_view`), so
//! what a theory pass may read or write of the orchestrator is what that
//! file names.

use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId, TermManager};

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

/// Scope-tracked undo entries recorded by a theory's axiom pass through
/// [`LemmaSink::record_trail`] so the orchestrator's `pop` retracts each
/// ledger entry in lockstep with the clauses it stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LemmaTrailEntry {
    /// A ground datatype-axiom instance was recorded in the ledger.
    DtAxiomInstance(TermId),
    /// A ground floating-point fold lemma was recorded in the ledger.
    FpFoldLemma(TermId),
    /// An arithmetic term received its defining axioms.
    ArithDefinedTerm(TermId),
    /// Integer-equality parity rows were harvested up to `watermark`.
    ParityScan {
        /// Number of rows stored before the new batch was appended.
        rows_len: usize,
        /// Assertion watermark before the scan advanced.
        watermark: usize,
    },
    /// A ground mod-2 parity lemma was recorded in the ledger.
    ParityLemma(TermId),
    /// A ground array-axiom instance was recorded in the ledger.
    ArrayAxiomInstance(TermId),
}

/// The orchestrator's write channel for a theory's axiom and lemma passes
/// (cvc5's `OutputChannel`, ADR 0030).
///
/// A pass emits ground lemmas and mints Boolean atoms through this trait,
/// and records each ledger mutation on the orchestrator's undo trail so
/// `push`/`pop` retracts clauses and dedup marks together.
pub trait LemmaSink {
    /// Encode `lemma` and assert it as a unit clause at the current
    /// assertion level.
    fn assert_ground_lemma(&mut self, lemma: TermId, manager: &mut TermManager);

    /// Encode `term` so it carries a SAT variable without asserting it
    /// true or false.
    fn ensure_atom(&mut self, term: TermId, manager: &mut TermManager);

    /// Record a scope-tracked undo entry in the orchestrator's trail.
    fn record_trail(&mut self, entry: LemmaTrailEntry);
}

/// The orchestrator's write channel for a theory's model passes and
/// whole-goal dispatches (ADR 0027, ADR 0030).
///
/// A theory proposes term-level values through this trait; the
/// orchestrator's certification layer decides whether the assembled
/// candidate satisfies every active assertion before publishing `sat`.
pub trait ModelSink {
    /// The value currently assigned to `term`, if any.
    fn get(&self, term: TermId) -> Option<TermId>;

    /// Record a solved assignment `term := value`.
    fn set(&mut self, term: TermId, value: TermId);

    /// Record an unconstrained completion `term := value`, distinct from
    /// a solved assignment.
    fn set_default(&mut self, term: TermId, value: TermId);

    /// Drop `term`'s assignment, if any.
    fn remove(&mut self, term: TermId);

    /// Whether `term`'s current value was chosen as an unconstrained default.
    fn is_defaulted(&self, term: TermId) -> bool;

    /// The full assignment map currently recorded.
    fn assignments(&self) -> &FxHashMap<TermId, TermId>;
}

/// Verdict of a theory's whole-goal dispatcher (`trans::dispatch`,
/// `ff_theory::dispatch`, `nlsat::dispatch`), writing any concrete model
/// witness into [`ModelSink`] (ADR 0030).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchVerdict {
    /// The goal is satisfiable (or δ-satisfiable for transcendentals); the
    /// witness has been written into the supplied [`ModelSink`].
    Sat,
    /// The goal is unsatisfiable.
    Unsat,
    /// The dispatcher owned the fragment but stopped at a budget or
    /// undecided point; the orchestrator reports `unknown`.
    Unknown,
}
