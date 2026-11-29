//! The views the orchestrator hands a theory's ground passes.
//!
//! A pass that reads the asserted goal and nothing else is the theory's and
//! lives in `nixie-theories`, written against [`Goal`]; this file is the one
//! place a view is built from the solver's state, so what a theory pass can
//! read of the orchestrator is what is named here (ADR 0030).

use nixie_theories::goal::{FpGoal, Goal};

use super::Solver;

impl Solver {
    /// The assertion roots, as a theory's ground passes read them.
    pub(crate) fn goal(&self) -> Goal<'_> {
        Goal::new(&self.asserted.assertions)
    }

    /// The goal with the floating-point scan's per-assertion cache.
    pub(super) fn fp_goal(&mut self) -> FpGoal<'_> {
        FpGoal {
            assertions: &self.asserted.assertions,
            fp_constraint_cache: &mut self.fp.fp_constraint_cache,
        }
    }

    /// Drop the floating-point scan's cache (the assertion stack moved).
    pub(super) fn invalidate_fp_cache(&mut self) {
        self.fp.fp_constraint_cache.clear();
    }
}
