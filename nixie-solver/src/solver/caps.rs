//! Completeness caps: observable and overridable for measurement runs.
//!
//! The eager set/bag reductions bound their identity products with caps
//! (`MAX_BAG_ELEMENTS`, `MAX_COUNT_ELEMENTS`, …). A cap firing is a
//! **completeness** event, not a heuristic one: the affected construct is
//! skipped and the honesty gate degrades a `Sat` to `Unknown`, while every
//! `Unsat` stays sound. Two measurement facilities exist so a corpus run
//! can answer "how much completeness would a higher cap buy, and at what
//! cost" without a rebuild:
//!
//! * `NIXIE_DEBUG_CAPS=1` – every firing emits one `[cap] <name>
//!   actual=<n> cap=<limit>` event at the `nixie_solver::caps` target.
//! * `NIXIE_CAPS=name=value,…` – a row of [`crate::knobs::SolverKnobs`]
//!   per cap, carried by the solver's configuration (ADR 0028); the
//!   reductions read the row where they are used.
//!
//! This module is instrumentation, not policy: the caps are the knobs'.

/// Record that `name` fired at `actual` (already known to exceed `limit`).
/// One line per firing under `NIXIE_DEBUG_CAPS`, so corpus runs tally
/// completeness loss without touching the verdicts.
pub(crate) fn report_fired(name: &str, actual: usize, limit: usize) {
    if tracing::enabled!(target: "nixie_solver::caps", tracing::Level::DEBUG) {
        tracing::debug!(target: "nixie_solver::caps", "[cap] {name} actual={actual} cap={limit}");
    }
}
