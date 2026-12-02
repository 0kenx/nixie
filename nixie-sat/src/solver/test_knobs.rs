//! Test-only overrides of a solver's experiment switches.
//!
//! A `Solver` reads its switches from its configuration's
//! [`SatKnobs`](crate::knobs::SatKnobs) (ADR 0028), so two solvers in one
//! process differ in any switch with no environment change, and a test
//! that wants an arm on builds a configuration with it on. The thread-locals
//! here are the convenience the crate's own tests use for that: a test sets
//! one before constructing a solver, and [`apply`] copies the overrides into
//! the configuration at construction – the same copy a caller's
//! `SolverConfig { knobs, .. }` makes. Parallel tests each construct their
//! own solver on their own thread, so the overrides never leak between
//! them, and no test touches the process environment.

use crate::knobs::SatKnobs;

thread_local! {
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static SWEEP: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static SWEEP_NULL: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static DEFINITIONS: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static SSR_BIN: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static ELS_PRE: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static FOLD_SKIP: core::cell::Cell<Option<(bool, u64)>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static GATE_SUB: core::cell::Cell<Option<bool>> = const { core::cell::Cell::new(None) };
    // stateless: test-only overrides of a solver's knobs at its construction, set by a test for its own run.
    static GATE_SUB_MIN: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
}

/// Copy the overrides this thread set into a configuration's knobs.
pub(crate) fn apply(knobs: &mut SatKnobs) {
    SWEEP.with(|c| {
        if let Some(v) = c.get() {
            knobs.kitten_sweep = v;
        }
    });
    SWEEP_NULL.with(|c| {
        if let Some(v) = c.get() {
            knobs.kitten_sweep_null = v;
        }
    });
    DEFINITIONS.with(|c| {
        if let Some(v) = c.get() {
            knobs.definitions = v;
        }
    });
    SSR_BIN.with(|c| {
        if let Some(v) = c.get() {
            knobs.ssr_binaries = v;
        }
    });
    ELS_PRE.with(|c| {
        if let Some(v) = c.get() {
            knobs.els_presearch = v;
        }
    });
    FOLD_SKIP.with(|c| {
        if let Some((armed, pct)) = c.get() {
            knobs.fold_bve_skip = armed;
            knobs.fold_bve_skip_pct = pct;
        }
    });
    GATE_SUB.with(|c| {
        if let Some(v) = c.get() {
            knobs.gate_subsume = v;
        }
    });
    GATE_SUB_MIN.with(|c| {
        if let Some(v) = c.get() {
            knobs.gate_subsume_min = v;
        }
    });
}

/// Override [`SatKnobs::kitten_sweep`] for the solvers this thread constructs.
pub(crate) fn set_kitten_sweep(v: Option<bool>) {
    SWEEP.with(|c| c.set(v));
}

/// Override [`SatKnobs::kitten_sweep_null`].
pub(crate) fn set_kitten_sweep_null(v: Option<bool>) {
    SWEEP_NULL.with(|c| c.set(v));
}

/// Override [`SatKnobs::definitions`].
pub(crate) fn set_definitions(v: Option<bool>) {
    DEFINITIONS.with(|c| c.set(v));
}

/// Override [`SatKnobs::ssr_binaries`].
pub(crate) fn set_ssr_binaries(v: Option<bool>) {
    SSR_BIN.with(|c| c.set(v));
}

/// Override [`SatKnobs::els_presearch`].
pub(crate) fn set_els_presearch(v: Option<bool>) {
    ELS_PRE.with(|c| c.set(v));
}

/// Override [`SatKnobs::fold_bve_skip`] and its percent.
pub(crate) fn set_fold_bve_skip(v: Option<(bool, u64)>) {
    FOLD_SKIP.with(|c| c.set(v));
}

/// Override [`SatKnobs::gate_subsume`].
pub(crate) fn set_gate_subsume(v: Option<bool>) {
    GATE_SUB.with(|c| c.set(v));
}

/// Override [`SatKnobs::gate_subsume_min`].
pub(crate) fn set_gate_subsume_min(v: Option<usize>) {
    GATE_SUB_MIN.with(|c| c.set(v));
}
