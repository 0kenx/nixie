//! Nixie Core – the term language and front end of the Nixie SMT solver.
//!
//! # Scope
//!
//! Every `pub mod` below is used from another crate, and that is the rule for
//! what lives here (issue #57; the list is kept true by deletion):
//!
//! * [`ast`] – hash-consed terms, sorts' users in every other crate
//!   ([`TermId`] handles into an arena); [`sort`] – the sort system, the
//!   reserved theory sorts and finite fields; [`interner`] – the symbol
//!   interner; [`reserved`] – reserved SMT-LIB names; [`error`] – the
//!   `NixieError`/`Result` every front end returns.
//! * [`smtlib`] – the SMT-LIB 2 parser and printer (`nixie-solver`, `nixie-cli`,
//!   the TLA+ front end, `nixie-wasm`); [`tactic`] – the tactic framework and
//!   its combinators (`nixie-sat`, `nixie-solver`, `nixie-theories`,
//!   `nixie-spacer`); [`rewrite`] and [`simplification`] – the rewrite engine
//!   the tactics and the solver's encoder run (`nixie-solver`, `bench`).
//! * [`ematching`] – the e-matching engine the solver's quantifier
//!   instantiation drives (`nixie-solver`); [`model`] – model construction and
//!   evaluation (`nixie-solver`); [`qe`] – arithmetic quantifier elimination
//!   (`QeLiteSolver`, the wasm `quantifier_elimination` API's engine);
//!   [`statistics`] – the solver's statistics block.
//! * `env` / `no_std` – the environment read and the `no_std` once-cell
//!   and mutex the other library crates build on; [`profiling`] (behind the
//!   `profiling` feature) – the scoped timers the instrumented builds use.
//!
//! The theories the solver runs are in `nixie-theories`, their combination in
//! `nixie-solver`; integer operator semantics (`div`, `mod`) come from
//! `nixie-math`, the exact-arithmetic crate this one depends on for them.
//! The crate no longer carries a Datalog engine, a theory layer, a second
//! `Tactic`/`Theory` trait set, a SAT `Config`, an arena allocator, a
//! resource manager, an unsat-core builder or an error-recovery framework:
//! none had a caller (issue #57).
//!
//! # Examples
//!
//! ## Creating Terms
//!
//! ```
//! use nixie_core::ast::TermManager;
//! use num_bigint::BigInt;
//!
//! let mut tm = TermManager::new();
//!
//! // Boolean terms
//! let p = tm.mk_var("p", tm.sorts.bool_sort);
//! let q = tm.mk_var("q", tm.sorts.bool_sort);
//! let and_pq = tm.mk_and(vec![p, q]);
//!
//! // Integer terms
//! let x = tm.mk_var("x", tm.sorts.int_sort);
//! let five = tm.mk_int(BigInt::from(5));
//! let ge = tm.mk_ge(x, five);
//! ```
//!
//! ## Parsing SMT-LIB2
//!
//! ```
//! use nixie_core::smtlib::parse_script;
//! use nixie_core::ast::TermManager;
//!
//! let input = r#"
//!     (declare-const x Int)
//!     (assert (> x 0))
//!     (check-sat)
//! "#;
//!
//! let mut tm = TermManager::new();
//! let commands = parse_script(input, &mut tm).unwrap();
//! ```
//!
//! ## Using Tactics
//!
//! ```
//! use nixie_core::tactic::{Goal, StatelessSimplifyTactic, Tactic};
//! use nixie_core::ast::TermManager;
//!
//! let mut tm = TermManager::new();
//!
//! // Create a goal with some formula
//! let t = tm.mk_true();
//! let f = tm.mk_false();
//! let or_tf = tm.mk_or(vec![t, f]);
//!
//! let goal = Goal::new(vec![or_tf]);
//! let tactic = StatelessSimplifyTactic;
//!
//! // Apply simplification
//! let result = tactic.apply(&goal);
//! ```

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]
#![cfg_attr(not(feature = "std"), no_std)]
#![deny(unsafe_code)]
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

/// The pieces the workspace's `no_std` builds use in place of `std` ones:
/// the shims of `nixie-base::no_std`, plus `F64Ext`, defined in `nixie-math`
/// and re-exported here so the crates above this one need no direct edge on it.
#[cfg(not(feature = "std"))]
pub mod no_std {
    pub use nixie_base::no_std::*;
    pub use nixie_math::F64Ext;
}

pub mod interner;
// `pub(crate)`: the EUF explanation cache was its only consumer outside
// this crate (issue #146 replaced it with the proof-forest walk); the
// simplifier's memo cache is the remaining one, and it lives here.
pub(crate) mod lru_cache;
pub mod prelude;

// ======== Always-available modules (no_std compatible) ========
pub mod ast;
#[cfg(feature = "profiling")]
pub use nixie_base::profiling;
pub use nixie_base::{env, error, knob_table};
pub mod knobs;
pub mod reserved;
pub mod rewrite;
pub mod simplification;
pub mod sort;

// ======== std-only modules ========
pub mod ematching;
#[cfg(feature = "std")]
pub mod model;
#[cfg(feature = "std")]
pub mod qe;
pub mod smtlib;
#[cfg(feature = "std")]
pub mod statistics;
pub mod tactic;

// ======== Always-available exports ========
pub use ast::{Term, TermId, TermKind, TermManager};
pub use error::{
    EnhancedError, NixieError, Result, extract_context_snippet, find_closest_match,
    levenshtein_distance,
};
pub use simplification::{AggressiveSimplifier, SimplificationConfig};
pub use sort::{DataTypeConstructor, Sort, SortId, SortKind};

// Rewrite exports
pub use rewrite::{
    ArithRewriter, BoolRewriter, BottomUpRewriter, BvRewriter, CompositeRewriter,
    IteratingRewriter, Monomial, Polynomial, RewriteConfig, RewriteContext, RewriteResult,
    RewriteStats, RewriteStrategy, Rewriter, StringRewriter,
};

// ======== std-only exports ========
#[cfg(feature = "profiling")]
pub use profiling::{
    ProfilingCategory, ProfilingCategorySnapshot, ProfilingSnapshot, ProfilingStats, ScopedTimer,
};
#[cfg(feature = "std")]
pub use statistics::{Statistics, Timer};

// Allocator exports

// Model exports
#[cfg(feature = "std")]
pub use model::{
    EvalResult, FuncEntry, FuncInterp, Model, ModelCompletion, ModelCompletionConfig,
    ModelEvaluator, Value, ValueFactory, ValueFactoryConfig,
};

// QE exports
#[cfg(feature = "std")]
pub use qe::{
    MbiConfig, MbiInterpolant, MbiSolver, MbiStats, QeLiteConfig, QeLiteResult, QeLiteSolver,
    QeLiteStats,
};
