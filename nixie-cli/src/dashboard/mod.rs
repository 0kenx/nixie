//! The dashboards.  `render` turns an SMT-COMP run's statistics into an HTML
//! report (`perf`, feature `bench`); `--dashboard` serves solver statistics
//! live over HTTP (`live`, feature `dashboard`).  Both are features of the
//! binary, off by default (issue #63).

#[cfg(feature = "bench")]
pub mod perf;

#[cfg(feature = "dashboard")]
mod live;

#[cfg(feature = "dashboard")]
pub use live::*;

#[cfg(all(test, feature = "dashboard"))]
mod tests;
