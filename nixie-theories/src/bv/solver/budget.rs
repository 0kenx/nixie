//! Resource budgets for the embedded bit-blasting SAT solver (finding U-Z12).
//!
//! # Why this exists
//!
//! [`BvSolver::check`] runs a *full* embedded solve (one
//! `nixie_sat::Solver::solve_with_assumptions`, see `scope.rs`) on its own
//! embedded solver, once per asserted bit-vector atom, from inside the enclosing
//! CDCL(T) search's `on_assignment` callback. Every budget poll in the
//! CDCL(T) layer – `TheoryManager::timed_out`, the `max_conflicts` comparison
//! against `Statistics::conflicts`, `check_core`'s round-boundary deadline –
//! sits *outside* that call. So a single bit-blasted `solve()` could run
//! unbounded, and it did: a 64x64 multiplier verification condition under
//! `(set-option :timeout 100)` answered after 17 s, 170x its budget, because
//! 99.95 % of the run was one uninterruptible embedded `solve()`.
//!
//! The fix is this module: the owning solver hands `BvSolver` a conflict
//! allowance and a wall-clock deadline with [`BvSolver::set_budget`], and every
//! embedded `solve()` is armed from them.
//!
//! # The allowance is a total, not a per-probe grant
//!
//! Two things make a naive `sat.set_max_conflicts(Some(n))` wrong here:
//!
//! * `nixie_sat::SolverStats::conflicts` is *cumulative* across `solve()` calls,
//!   so a fixed ceiling of `n` would only be right for the very first probe;
//! * `BvSolver::reset` calls `sat.reset()`, which zeroes those statistics, and
//!   `nixie-solver`'s `Solver::rebase_theory_state` calls `BvSolver::reset` once
//!   per check **and again on every repair round** – so a budget expressed
//!   purely in terms of the embedded statistics would silently re-arm in full
//!   several times inside one `(check-sat)`.
//!
//! [`BvSolver::conflicts_spent`] is therefore an accumulator owned by
//! `BvSolver`, deliberately **not** cleared by `reset()`, and each probe's
//! ceiling is computed relative to the embedded solver's current conflict count
//! ([`BvSolver::apply_budget_to_embedded`]). The allowance is re-armed only by
//! [`BvSolver::set_budget`], which the owning solver calls once per
//! `check_core` – so `(set-option :max-conflicts N)` bounds the *total*
//! bit-blasting work of a check-sat, however many probes and repair rounds it
//! takes.

use super::BvSolver;
use crate::prelude::Arc;

/// The embedded bit-vector search's own counters, summed over every embedded
/// `solve()` this solver has run.
///
/// On two routes the embedded engine alone searches a bit-vector goal – the
/// lazy one, and the eager dispatch's one bit-blast and one SAT run – and
/// the counters of that search were in no report: the main core's
/// `SolverStats` is another solver's, and `--stats` read `Conflicts: 0` over
/// a search of a hundred. These four travel beside them
/// (`nixie_sat::SolverStats::embedded_conflicts` and siblings), summed the
/// same way the budget's allowance is: charged per solve against a snapshot
/// taken just before it, because [`crate::theory::Theory::reset`] zeroes the
/// embedded solver's own statistics once per check and again on every repair
/// round, and never reset – a total for the solver's life.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct EmbeddedStats {
    /// Conflicts of every embedded solve.
    pub conflicts: u64,
    /// Decisions of every embedded solve.
    pub decisions: u64,
    /// Propagations of every embedded solve.
    pub propagations: u64,
    /// Restarts of every embedded solve.
    pub restarts: u64,
}

impl EmbeddedStats {
    /// Add what the embedded solver counted between two snapshots of its
    /// statistics (saturating: a reset between them can only lower `after`).
    fn charge(&mut self, before: &nixie_sat::SolverStats, after: &nixie_sat::SolverStats) {
        self.conflicts = self
            .conflicts
            .saturating_add(after.conflicts.saturating_sub(before.conflicts));
        self.decisions = self
            .decisions
            .saturating_add(after.decisions.saturating_sub(before.decisions));
        self.propagations = self
            .propagations
            .saturating_add(after.propagations.saturating_sub(before.propagations));
        self.restarts = self
            .restarts
            .saturating_add(after.restarts.saturating_sub(before.restarts));
    }
}

impl BvSolver {
    /// Bound every embedded `solve()` this solver runs.
    ///
    /// * `max_conflicts` – a **total** conflict allowance across all probes and
    ///   all repair rounds until the next `set_budget`, not a per-probe grant.
    ///   `None` means unbounded. Calling this re-arms the allowance: the
    ///   accumulator behind [`Self::conflicts_spent`] is reset to zero, so the
    ///   caller decides the budget's period (`nixie-solver` arms it once per
    ///   `check_core`, making the period one `(check-sat)`).
    /// * `deadline` – a wall-clock instant shared by every embedded solve, so a
    ///   timeout stays a bound on the whole check rather than becoming a
    ///   per-probe bound. `None` means no deadline. On a target with no clock
    ///   (`wasm32-unknown-unknown`, or a `--no-default-features` build) the
    ///   frozen `nixie_time::Instant` makes this a documented no-op and
    ///   `max_conflicts` is the only working budget; see the `nixie_time` crate
    ///   docs.
    ///
    /// A budget can only turn a verdict into `TheoryResult::Unknown`, never
    /// into a different definite answer: an exhausted embedded solve reports
    /// `SolverResult::Unknown`, which `check()` maps to `TheoryResult::Unknown`
    /// and the theory manager turns into an overall `unknown`.
    pub fn set_budget(
        &mut self,
        max_conflicts: Option<u64>,
        deadline: Option<nixie_time::Instant>,
    ) {
        self.budget.max_conflicts = max_conflicts;
        self.budget.deadline = deadline;
        self.budget.conflicts_spent = 0;
    }

    /// Hand the embedded solves the caller's interrupt flag (`None` takes it
    /// back). It is armed on the embedded solver with the deadline at every
    /// `solve()`, so a flag raised while one is running ends it with
    /// `SolverResult::Unknown` – a cancel reaches an embedded solve on the
    /// same terms as the wall-clock limit does, and no verdict can change
    /// but into `unknown`.
    pub fn set_interrupt(&mut self, interrupt: Option<Arc<core::sync::atomic::AtomicBool>>) {
        self.budget.interrupt = interrupt;
    }

    /// Embedded SAT conflicts charged against the current allowance so far.
    ///
    /// Survives [`crate::theory::Theory::reset`] (which zeroes the embedded
    /// solver's own statistics), and is cleared only by [`Self::set_budget`].
    /// Exposed so a caller – or a test – can see how much of the third budget
    /// `(set-option :max-conflicts N)` installs has actually been spent; the
    /// other two (outer Boolean conflicts, theory conflicts) are visible
    /// through `nixie-solver`'s `Solver::stats()` and `Solver::get_statistics()`
    /// respectively.
    #[must_use]
    pub fn conflicts_spent(&self) -> u64 {
        self.budget.conflicts_spent
    }

    /// The embedded search's counters over this solver's life: conflicts,
    /// decisions, propagations and restarts of every embedded `solve()`,
    /// summed across the resets that zero the embedded solver's own
    /// statistics. The budget's `conflicts_spent` above is re-armed by
    /// [`Self::set_budget`]; this one is not, so that a report of a whole
    /// run can show the work a bit-vector cell cost.
    #[must_use]
    pub fn embedded_stats(&self) -> EmbeddedStats {
        self.budget.search
    }

    /// The conflict allowance still unspent (`None` = unbounded).
    pub(crate) fn remaining_conflict_budget(&self) -> Option<u64> {
        self.budget
            .max_conflicts
            .map(|total| total.saturating_sub(self.budget.conflicts_spent))
    }

    /// Arm the embedded solver for one `solve()`: install the shared deadline
    /// and interrupt flag, and a conflict ceiling `allowance` above the
    /// conflicts it has already counted. `None` clears the ceiling.
    pub(crate) fn apply_budget_to_embedded(&mut self, allowance: Option<u64>) {
        self.sat.set_deadline(self.budget.deadline);
        match self.budget.interrupt.clone() {
            Some(flag) => self.sat.set_interrupt(flag),
            None => self.sat.clear_interrupt(),
        }
        // Computed into a local first: `stats()` borrows `self.sat` immutably
        // and `set_max_conflicts` borrows it mutably, so the ceiling must not be
        // produced inside the argument expression.
        let ceiling = allowance.map(|a| self.sat.stats().conflicts.saturating_add(a));
        self.sat.set_max_conflicts(ceiling);
    }

    /// Charge the conflicts the embedded solver accumulated since `before`
    /// (a snapshot of `sat.stats()` taken immediately before the `solve()`)
    /// against the total allowance, and its decisions, propagations and
    /// restarts over the same span into [`Self::embedded_stats`].
    pub(crate) fn charge_embedded_conflicts(&mut self, before: &nixie_sat::SolverStats) {
        let after = self.sat.stats();
        self.budget.conflicts_spent = self
            .budget
            .conflicts_spent
            .saturating_add(after.conflicts.saturating_sub(before.conflicts));
        self.budget.search.charge(before, after);
    }
}
