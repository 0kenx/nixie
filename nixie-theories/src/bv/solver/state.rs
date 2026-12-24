//! The components of [`super::BvSolver`] that have one owner (ADR 0029
//! rule 3): fields only one of the solver's files touches, or one concern,
//! live in a struct of their own, and the flat solver holds the struct.

use super::{ComparisonKey, Sig};
use crate::prelude::*;
use nixie_core::TermId;
use nixie_sat::{LBool, Lit, Solver as SatSolver, Var};
use smallvec::SmallVec;

/// The conflict and wall-clock budget of the embedded search, and the
/// conflicts spent against it – total across embedded resets and repair
/// rounds; re-armed explicitly.
#[derive(Debug, Default)]
pub(super) struct Budget {
    pub(super) max_conflicts: Option<u64>,
    pub(super) deadline: Option<nixie_time::Instant>,
    /// The caller's interrupt flag, shared by every embedded solve as the
    /// deadline is; `None` until the owning solver hands one over.
    pub(super) interrupt: Option<Arc<core::sync::atomic::AtomicBool>>,
    pub(super) conflicts_spent: u64,
    /// The embedded search's counters over the solver's life, charged per
    /// solve beside the allowance and never re-armed
    /// ([`super::BvSolver::embedded_stats`]).
    pub(super) search: super::EmbeddedStats,
}

/// The interning caches: one SAT variable per equality, per signed and
/// unsigned comparison, per clause selector.
#[derive(Debug, Default)]
pub(super) struct Caches {
    /// Equality `(a, b)` → the SAT variable of `a = b`.
    pub(super) eq: FxHashMap<(TermId, TermId), Var>,
    /// Signed less-than comparisons `(a, b)` → the SAT variable of
    /// `a < b`, signed.
    pub(super) slt: FxHashMap<ComparisonKey, Var>,
    /// Clause selector → its SAT variable.
    pub(super) clause_selectors: FxHashMap<SmallVec<[Lit; 4]>, Var>,
    /// Unsigned less-than comparisons `(a, b)` → the SAT variable of
    /// `a < b`, unsigned; tracked for conflict detection.
    pub(super) ult: FxHashMap<ComparisonKey, Var>,
}

/// Gate sharing over the structural hash on operand pairs.
///
/// Identical gates share one output variable and one clause set, exactly
/// z3's expression-level sharing (`BuchwaldFried`'s two equal products over
/// the same operand bits share every partial product and adder).  Journaled
/// by construction: entries are only inserted at base scope
/// ([`super::BvSolver::at_base_scope`]) and gate clauses are root clauses
/// over never-reindexed variables, so no pop can invalidate a hit.
#[derive(Debug, Default)]
pub(super) struct GateHashes {
    /// Whether the hash is probed at all (default on; `NIXIE_BV_GATE_SH=0`
    /// opts out).
    pub(super) probe: bool,
    /// The structural hash of AND gates, keyed on the sorted operand pair.
    pub(super) and_: FxHashMap<(u64, u64), Sig>,
    /// The structural hash of XOR gates.
    pub(super) xor_: FxHashMap<(u64, u64), Sig>,
    /// The structural hash of OR gates.
    pub(super) or_: FxHashMap<(u64, u64), Sig>,
}

/// What an external `build_with` window parks, and what it reuses across the
/// windows of a unified generation.
#[derive(Debug, Default)]
pub(super) struct ExternalBuild {
    /// The embedded SAT instance while the window is open (`build_with`
    /// parks it here so the solver's `sat` can hold the caller's core).
    pub(super) parked_sat: Option<SatSolver>,
    /// The embedded instance's reserved constant-bit pair, saved while the
    /// window is open so `build_with` can restore it exactly.
    pub(super) parked_const: Option<(Var, Var)>,
    /// The external instance's reserved constant-bit pair.  Created on the
    /// first `build_with` window of a unified generation and reused by every
    /// later window of that generation (the caller's instance persists across
    /// windows); cleared when the generation ends so a *different* caller
    /// instance can never inherit another instance's constant vars.
    pub(super) external_const: Option<(Var, Var)>,
}

/// The model the solver reads back.
#[derive(Debug, Default)]
pub(super) struct ModelSnapshot {
    /// The embedded SAT model at the most recent SAT `check()`, taken
    /// *before* `backtrack_to_root()` discards the live trail.  Without this
    /// snapshot, `get_value` would read an all-`Undef` (→ 0) trail after
    /// backtracking, producing degenerate counterexample models.
    pub(super) last_sat: Vec<LBool>,
    /// Whether that snapshot still matches the embedded instance.
    pub(super) is_current: bool,
    /// Model snapshot adopted from the caller's main core (unified mode).
    /// Preferred by `read_model_bit` over the embedded instance's snapshot:
    /// in a unified generation every bit var belongs to the caller's var
    /// space, and only the caller's model assigns them.
    pub(super) adopted: Vec<LBool>,
}
