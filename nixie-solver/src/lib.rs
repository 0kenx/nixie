//! Nixie Solver - Main CDCL(T) SMT Solver
//!
//! This crate provides the main solver API that orchestrates:
//! - SAT core (CDCL)
//! - Theory solvers (EUF, LRA, LIA, BV)
//! - Tactic framework
//! - Parallel portfolio solving

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]
#![allow(clippy::collapsible_if)]
#![allow(clippy::only_used_in_recursion)]
#![allow(clippy::for_kv_map)]
#![allow(clippy::too_many_arguments)]
//!
//! # Examples
//!
//! ## Basic Boolean Satisfiability
//!
//! ```
//! use nixie_solver::{Solver, SolverResult};
//! use nixie_core::ast::TermManager;
//!
//! let mut solver = Solver::new();
//! let mut tm = TermManager::new();
//!
//! // Create boolean variables
//! let p = tm.mk_var("p", tm.sorts.bool_sort);
//! let q = tm.mk_var("q", tm.sorts.bool_sort);
//!
//! // Assert p AND q
//! let formula = tm.mk_and(vec![p, q]);
//! solver.assert(formula, &mut tm);
//!
//! // Check satisfiability
//! match solver.check(&mut tm) {
//!     SolverResult::Sat => tracing::info!("Satisfiable!"),
//!     SolverResult::Unsat => tracing::info!("Unsatisfiable!"),
//!     SolverResult::Unknown => tracing::info!("Unknown"),
//! }
//! ```
//!
//! ## Integer Arithmetic
//!
//! ```
//! use nixie_solver::{Solver, SolverResult};
//! use nixie_core::ast::TermManager;
//! use num_bigint::BigInt;
//!
//! let mut solver = Solver::new();
//! let mut tm = TermManager::new();
//!
//! solver.set_logic("QF_LIA");
//!
//! // Create integer variable
//! let x = tm.mk_var("x", tm.sorts.int_sort);
//!
//! // Assert: x >= 5 AND x <= 10
//! let five = tm.mk_int(BigInt::from(5));
//! let ten = tm.mk_int(BigInt::from(10));
//! solver.assert(tm.mk_ge(x, five), &mut tm);
//! solver.assert(tm.mk_le(x, ten), &mut tm);
//!
//! // Should be satisfiable
//! assert_eq!(solver.check(&mut tm), SolverResult::Sat);
//! ```
//!
//! ## Incremental Solving with Push/Pop
//!
//! ```
//! use nixie_solver::{Solver, SolverResult};
//! use nixie_core::ast::TermManager;
//!
//! let mut solver = Solver::new();
//! let mut tm = TermManager::new();
//!
//! let p = tm.mk_var("p", tm.sorts.bool_sort);
//! solver.assert(p, &mut tm);
//!
//! // Push a new scope
//! solver.push();
//! let q = tm.mk_var("q", tm.sorts.bool_sort);
//! solver.assert(q, &mut tm);
//! assert_eq!(solver.check(&mut tm), SolverResult::Sat);
//!
//! // Pop back to previous scope
//! solver.pop();
//! assert_eq!(solver.check(&mut tm), SolverResult::Sat);
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]
// Without `std`, every item whose only users are `std`-gated (file tracers,
// thread-backed combinators, environment probes behind them) is unused by
// construction; the configuration is still compiled warning-clean otherwise.
#![cfg_attr(
    not(feature = "std"),
    allow(dead_code, unused_variables, unused_assignments, unused_mut)
)]

// Native builds must never silently end up on nixie-time's frozen stub clock
// (the `nixie-time/std` feature in this crate's manifest is what selects the
// real one; see nixie-time/src/lib.rs). The frozen clock is *by design* in the
// two configurations the cfg excludes: `no_std` (`--no-default-features`) and
// `wasm32-unknown-unknown`, which has no clock.
#[cfg(all(
    feature = "std",
    not(all(target_arch = "wasm32", target_os = "unknown"))
))]
const _: () = assert!(!nixie_time::IS_FROZEN, "nixie-time/std must be forwarded");

#[cfg(not(feature = "std"))]
extern crate alloc;

mod env;

mod prelude;

mod context;
mod optimization;
pub mod resource_limits;
mod simplify;
pub mod skolemization;
mod solver;

pub use context::Context;
#[cfg(feature = "std")]
pub use nixie_proof::replay::VerificationResult;
pub use optimization::{Objective, ObjectiveKind, OptimizationResult, Optimizer, ParetoPoint};
#[cfg(feature = "std")]
pub use solver::{CpLemma, CpProof};

pub use solver::{
    CertificationMode, Model, Proof, ProofStep, Solver, SolverConfig, SolverResult, TheoryMode,
    set_encode_depth_limit,
};

// Re-export types from nixie-sat
pub use nixie_sat::{RestartStrategy, SolverStats};

// Re-export theory combination types from nixie-theories
pub use nixie_theories::{EqualityNotification, TheoryCombination};

/// The graph propagator's maintenance counters (diagnosis; see
/// `nixie_theories::graph::TraceKind`), re-exported so CLI-level tooling
/// can print them without a direct dependency edge.
pub use nixie_theories::graph::{TRACE as GRAPH_TRACE, TraceKind as GraphTraceKind};

/// The arithmetic simplex's slice-6 candidate-scan counters (diagnosis; see
/// [`S6ScanKind`]), re-exported for the same reason as [`GRAPH_TRACE`].
pub use nixie_theories::arithmetic::{S6_SCAN_TRACE, S6ScanKind};

// Phase 2 enhancements
pub mod conflict;
pub mod model;

// MBQI module (Model-Based Quantifier Instantiation)
pub mod mbqi;

// Z3 API compatibility layer (std-only)
#[cfg(feature = "std")]
pub mod z3_compat;

// Debugging support: state snapshots / DOT graphs, event tracing, conflict and
// UNSAT explanation, and model minimization.
pub mod debug;

// Read-only structural invariant checks over the solver's own bookkeeping.
pub mod invariants;

/// Exact heaplets with Boolean combinations and integer data.
#[cfg(feature = "std")]
pub mod heap;
