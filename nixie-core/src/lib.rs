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

/// The process environment, read once per process and served from a snapshot.
///
/// This module is the library crates' one environment-parsing entry point
/// (issue #55). The `NIXIE_*` knobs the solver reads where they are used are
/// looked up with [`env::get`] / [`env::get_os`], and both answer from a
/// [`env::snapshot`] captured the first time anything asks – a single pass over
/// the process environment, after which no call site performs a `getenv`:
/// a probe consulted per propagation costs a hash lookup, not a walk (the
/// uncached form measured ~108 M `getenv` calls, two thirds of a run's
/// cycles, on `s38584.cnf`). A variable set after the first read is not
/// seen: set knobs before the first solve, as every test that sets one
/// already does.
///
/// Without an operating system the snapshot is empty and every lookup
/// answers [`env::VarError::NotPresent`] / `None`, so a `no_std` build compiles
/// the same call sites and every gated path takes its "off" branch – exactly
/// as on `wasm32-unknown-unknown`, where there is no environment either.
/// The typed `Config` structs remain the public interface; the knobs are
/// diagnostics and experiment switches, listed in `docs/ENVIRONMENT.md`.
pub mod env {
    /// Why a [`get`] lookup failed.
    #[cfg(feature = "std")]
    pub use std::env::VarError;

    /// Why a [`get`] lookup failed. Without an operating system every lookup
    /// is [`VarError::NotPresent`].
    #[cfg(not(feature = "std"))]
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum VarError {
        /// The variable is not set (always, without an operating system).
        NotPresent,
        /// Kept for signature parity with `std::env::VarError`; never produced.
        NotUnicode,
    }

    #[cfg(feature = "std")]
    use std::ffi::OsStr;
    /// The platform string [`get_os`] returns.
    #[cfg(feature = "std")]
    pub use std::ffi::OsString;

    /// The platform string [`get_os`] returns: a type with no values, since
    /// there is no environment to read one from.
    #[cfg(not(feature = "std"))]
    pub type OsString = core::convert::Infallible;

    /// The environment as it stood at the first lookup of the process.
    ///
    /// The one place the library crates touch the operating system's
    /// environment: a single `vars_os` pass, kept as a map so that a lookup
    /// is a hash probe. Captured lazily, so a test that sets a knob as its
    /// first statement is honoured.
    #[cfg(feature = "std")]
    pub struct Snapshot {
        vars: std::collections::HashMap<OsString, OsString>,
    }

    #[cfg(feature = "std")]
    impl Snapshot {
        fn capture() -> Self {
            Self {
                vars: std::env::vars_os().collect(),
            }
        }
    }

    #[cfg(feature = "std")]
    static SNAPSHOT: std::sync::OnceLock<Snapshot> = std::sync::OnceLock::new();

    /// The process's environment snapshot, capturing it on first use.
    #[cfg(feature = "std")]
    pub fn snapshot() -> &'static Snapshot {
        SNAPSHOT.get_or_init(Snapshot::capture)
    }

    /// The process's environment snapshot: there is no environment to
    /// snapshot without an operating system, and nothing to return.
    #[cfg(not(feature = "std"))]
    pub fn snapshot() {}

    /// The environment variable `key`, as it stood at the first lookup of the
    /// process ([`snapshot`]). `Err(VarError::NotPresent)` when unset,
    /// `Err(VarError::NotUnicode(_))` when set but not Unicode.
    #[cfg(feature = "std")]
    #[inline]
    pub fn get<K: AsRef<OsStr>>(key: K) -> Result<std::string::String, VarError> {
        match snapshot().vars.get(key.as_ref()) {
            Some(value) => value.clone().into_string().map_err(VarError::NotUnicode),
            None => Err(VarError::NotPresent),
        }
    }

    /// The environment variable `key`: never set, without an operating system.
    #[cfg(not(feature = "std"))]
    #[inline]
    pub fn get<K: AsRef<str>>(_key: K) -> Result<alloc::string::String, VarError> {
        Err(VarError::NotPresent)
    }

    /// The environment variable `key` as a platform string, as it stood at the
    /// first lookup of the process ([`snapshot`]).
    #[cfg(feature = "std")]
    #[inline]
    pub fn get_os<K: AsRef<OsStr>>(key: K) -> Option<OsString> {
        snapshot().vars.get(key.as_ref()).cloned()
    }

    /// The environment variable `key` as a platform string: there is none
    /// without an operating system.
    #[cfg(not(feature = "std"))]
    #[inline]
    pub fn get_os<K: AsRef<str>>(_key: K) -> Option<OsString> {
        None
    }

    /// Whether `key` is set in the snapshot (a bare on/off knob).
    #[cfg(feature = "std")]
    #[inline]
    pub fn is_set<K: AsRef<OsStr>>(key: K) -> bool {
        snapshot().vars.contains_key(key.as_ref())
    }

    /// Whether `key` is set: never, without an operating system.
    #[cfg(not(feature = "std"))]
    #[inline]
    pub fn is_set<K: AsRef<str>>(_key: K) -> bool {
        false
    }

    #[cfg(all(test, feature = "std"))]
    mod tests {
        use super::*;

        #[test]
        fn an_unset_variable_is_not_present_and_a_set_one_reads_back() {
            // `PATH` is set on every development machine; a `NIXIE_TEST_*`
            // name is not.
            assert!(get("PATH").is_ok(), "PATH is in the snapshot");
            assert_eq!(get("NIXIE_TEST_UNSET_PROBE"), Err(VarError::NotPresent));
            assert!(!is_set("NIXIE_TEST_UNSET_PROBE"));
        }

        #[test]
        fn the_snapshot_is_captured_once() {
            assert!(core::ptr::eq(snapshot(), snapshot()));
        }
    }
}

/// The pieces the workspace's `no_std` builds use in place of `std` ones.
///
/// Present only without the `std` feature: under `std` the originals are used
/// and a call site is written once either way (the crate preludes pick).
#[cfg(not(feature = "std"))]
pub mod no_std {
    /// The `std`-only `f64` methods for `no_std` builds (defined in
    /// `nixie-math`, re-exported so the crates above this one need no direct
    /// edge on it).
    pub use nixie_math::F64Ext;

    /// [`std::sync::OnceLock`]'s shape: a cell a `static` can hold, which the
    /// first `get_or_init` initializes and every later one reads.
    ///
    /// `core` has no `Sync` once-cell, and this crate and the ones above it
    /// forbid `unsafe`, so the storage is `spin::once::Once` – `Sync` for
    /// `T: Send + Sync` through its own atomics, which this newtype inherits.
    /// As with `std`'s, the initializing closure may run more than once if two
    /// threads race; only one result is kept.
    pub struct OnceLock<T> {
        inner: spin::once::Once<T>,
    }

    impl<T> OnceLock<T> {
        /// A cell with no value yet.
        pub const fn new() -> Self {
            Self {
                inner: spin::once::Once::new(),
            }
        }

        /// The value, if initialized.
        pub fn get(&self) -> Option<&T> {
            self.inner.get()
        }

        /// The value, initializing it with `f` on the first call.
        pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
            self.inner.call_once(f)
        }
    }

    impl<T: Default> Default for OnceLock<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: core::fmt::Debug> core::fmt::Debug for OnceLock<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("OnceLock")
                .field("value", &self.get())
                .finish()
        }
    }

    /// [`std::sync::Mutex`]'s shape over `spin::mutex::Mutex`: a lock an
    /// `Arc` can share across threads, `Sync` for `T: Send` through the
    /// spin lock's own atomics. `lock` keeps the original's `Result`, so a
    /// poison-aware call site (`if let Ok(g) = m.lock()`) is written once;
    /// the `Err` is a [`PoisonError`] that is never produced.
    pub struct Mutex<T: ?Sized> {
        inner: spin::mutex::Mutex<T>,
    }

    impl<T> Mutex<T> {
        /// A lock holding `value`.
        pub const fn new(value: T) -> Self {
            Self {
                inner: spin::mutex::Mutex::new(value),
            }
        }

        /// The value, consuming the lock.
        pub fn into_inner(self) -> T {
            self.inner.into_inner()
        }
    }

    impl<T: ?Sized> Mutex<T> {
        /// The lock's guard, which dereferences to the value.
        ///
        /// The `Err` arm exists for the poison-aware call sites; a spin lock
        /// cannot be poisoned, so it is never produced.
        pub fn lock(&self) -> Result<MutexGuard<'_, T>, PoisonError> {
            Ok(self.inner.lock())
        }
    }

    /// `std::sync::PoisonError`'s shape: the `Err` of [`Mutex::lock`], never
    /// produced (kept as a distinct, inhabited type so the call sites' `Err`
    /// arms stay refutable rather than dead).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct PoisonError;

    impl<T: Default> Default for Mutex<T> {
        fn default() -> Self {
            Self::new(T::default())
        }
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for Mutex<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("Mutex")
                .field("value", &self.inner.lock())
                .finish()
        }
    }

    /// The guard [`Mutex::lock`] returns.
    pub type MutexGuard<'a, T> = spin::mutex::MutexGuard<'a, T>;

    /// The stand-in for a `thread_local!` `Cell<T>` in a build without threads:
    /// the one thread there is shares one cell, with the same `get`/`set`/
    /// `replace` and a `with` that hands out `&self`. One type per primitive,
    /// so that `new` is `const` and a `static` can hold one.
    macro_rules! local_cell {
        ($name:ident, $t:ty, $atomic:ty) => {
            /// A shared cell holding a primitive.
            pub struct $name($atomic);

            impl $name {
                /// A cell holding `value`.
                pub const fn new(value: $t) -> Self {
                    Self(<$atomic>::new(value))
                }

                /// The value.
                pub fn get(&self) -> $t {
                    self.0.load(core::sync::atomic::Ordering::Relaxed)
                }

                /// Sets the value.
                pub fn set(&self, value: $t) {
                    self.0.store(value, core::sync::atomic::Ordering::Relaxed);
                }

                /// Sets the value and returns the old one.
                #[allow(dead_code)]
                pub fn replace(&self, value: $t) -> $t {
                    self.0.swap(value, core::sync::atomic::Ordering::Relaxed)
                }

                /// `thread_local!`'s `with`, for the call sites written against it.
                pub fn with<R>(&self, f: impl FnOnce(&Self) -> R) -> R {
                    f(self)
                }
            }
        };
    }
    local_cell!(LocalBool, bool, core::sync::atomic::AtomicBool);
    local_cell!(LocalU32, u32, core::sync::atomic::AtomicU32);
    local_cell!(LocalU64, u64, core::sync::atomic::AtomicU64);
    local_cell!(LocalUsize, usize, core::sync::atomic::AtomicUsize);
}

pub mod interner;
pub(crate) mod lru_cache;
mod prelude;

// ======== Always-available modules (no_std compatible) ========
pub mod ast;
pub mod error;
#[cfg(feature = "profiling")]
pub mod profiling;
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
    ArithRewriter, ArrayRewriter, BoolRewriter, BottomUpRewriter, BvRewriter, CompositeRewriter,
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
    EvalCache, EvalResult, FuncEntry, FuncInterp, ImplicantConfig, ImplicantExtractor, Model,
    ModelCompletion, ModelCompletionConfig, ModelEvaluator, PrimeImplicant, Value, ValueFactory,
    ValueFactoryConfig,
};

// QE exports
#[cfg(feature = "std")]
pub use qe::{
    MbiConfig, MbiInterpolant, MbiSolver, MbiStats, QeLiteConfig, QeLiteResult, QeLiteSolver,
    QeLiteStats, TermGraph, TermGraphConfig, TermGraphStats, TermNode, TermNodeKind,
};
