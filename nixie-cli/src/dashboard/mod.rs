//! The dashboards.  `render` turns an SMT-COMP run's statistics into an HTML
//! report (`perf`, feature `bench`); `--dashboard` shows a solve's own
//! counters live over HTTP and lets the page pause it and cancel it (`live`,
//! feature `dashboard`).  Both are features of the binary, off by default
//! (issue #63).

#[cfg(feature = "bench")]
pub mod perf;

#[cfg(feature = "dashboard")]
mod live;

/// The calls every solve makes, watched or not: without the `dashboard`
/// feature they are the no-ops below, so no call site carries a `cfg`.
///
/// They are `pub` because this module is compiled into the library as well
/// as the binary, and in the library nothing calls them: less than `pub`
/// would be dead code there.
#[cfg(feature = "dashboard")]
pub use live::{
    DashboardState, arm_sat, attach, begin_sat, current, finish_sat, install, run_cancelled, serve,
};

#[cfg(not(feature = "dashboard"))]
pub mod live {
    //! Without the `dashboard` feature the solves run unwatched: the same
    //! calls, and none of the work.
    use nixie_sat::SolverStats;
    use std::sync::Arc;
    use std::sync::atomic::AtomicBool;
    use std::time::Instant;

    /// No dashboard: nothing to attach a context to.
    pub fn attach(_ctx: &mut nixie_solver::Context) {}

    /// No dashboard: the caller arms an interrupt of its own.
    pub fn arm_sat(
        _sat: &mut nixie_sat::Solver,
        _deadline: Option<Instant>,
    ) -> Option<Arc<AtomicBool>> {
        None
    }

    /// No dashboard: a solve begins unwatched.
    pub fn begin_sat(_baseline: &SolverStats) {}

    /// No dashboard: a solve ends unwatched.
    pub fn finish_sat(_stats: &SolverStats) {}

    /// No dashboard: nothing was cancelled.
    pub fn run_cancelled() -> bool {
        false
    }
}

#[cfg(not(feature = "dashboard"))]
pub use live::{arm_sat, attach, begin_sat, finish_sat, run_cancelled};
