//! Utility functions for term manipulation and analysis
//!
//! Every public walker here used to recurse once per term-nesting level with
//! no depth guard, so a term nested deep enough -- constructible directly
//! through `TermManager`'s builder API, not just via the SMT-LIB parser and
//! its `MAX_PARSE_DEPTH` -- crashed the process with a native stack overflow
//! instead of returning a value. None of these functions has an error
//! channel (they return a plain `u64`/`bool`/`usize`/`TermId`), so a depth
//! *cap* could only silently return a wrong answer -- exactly the "silent
//! fallthrough" anti-pattern this project spent the 0.3.1 release
//! eliminating elsewhere. Every walker below is instead driven by an
//! explicit heap-allocated stack, mirroring the precedent set by
//! `smtlib/parser/terms.rs` in this same release.
//!
//! This module is split into files along the shape of each walk (so that no
//! single file approaches the workspace's 2000-line ceiling):
//!
//! * `stats` -- `is_ground`, `term_complexity`, `compute_statistics` and
//!   the predicate/search helpers that were already iterative.
//! * `tests` -- the behavioral suite plus the depth/stack-overflow
//!   regression tests added for this conversion.

mod stats;
#[cfg(test)]
mod tests;

pub use stats::is_ground;
#[cfg(test)]
pub(crate) use stats::{compute_statistics, count_operations, find_terms, term_complexity};
