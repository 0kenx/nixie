//! Nixie SAT Solver - High-performance CDCL SAT solver
//!
//! This crate implements a Conflict-Driven Clause Learning (CDCL) SAT solver
//! with the following features:
//! - Two-watched literals scheme for efficient unit propagation
//! - Multiple branching heuristics (VSIDS, LRB, CHB, VMTF)
//! - Clause learning with first-UIP scheme and recursive minimization
//! - Preprocessing (BCE, BVE, subsumption elimination)
//! - Incremental solving (push/pop)
//! - DRAT/LRAT proof logging, fully wired into the CDCL search (including
//!   recursive clause minimization with RUP-chain extension). Enable with
//!   [`Solver::enable_drat_proof`] / [`Solver::enable_lrat_proof`] (text or
//!   binary) *before* adding clauses; `solve()` then streams a checkable proof
//!   – derived clauses with RUP hint chains assembled during 1-UIP conflict
//!   analysis (and extended per minimized literal), id-based deletions, and the
//!   empty clause on UNSAT. Level-0 propagations are flushed to explicit
//!   derived units so the chain invariant holds. The LRAT proof is verified by
//!   `lrat-check` (vendored under `tools/`). See the `proof` module for the
//!   tracer/dispatcher architecture (faithful port of cadical's
//!   `Proof`/`Tracer`).
//! - Local search integration
//! - Parallel portfolio solving
//! - AllSAT enumeration
//!
//! # Threading and cancellation model
//!
//! The search core is deliberately **single-threaded**, matching CaDiCaL
//! (see `cadical.cpp`: the parallelism that exists – `parallel/`,
//! `portfolio` – drives *independent* `Solver` instances share-nothing and
//! is layered on top of this contract, not inside it).
//!
//! * **Reentrant across instances.** A [`Solver`] owns all of its state
//!   (trail, clause arena, heuristics, proof streams). The crate carries no
//!   mutable global state – its only static is a write-once `OnceLock<bool>`
//!   caching the `NIXIE_TRACE_DECISIONS` environment probe – so separate
//!   `Solver` objects may be constructed and solved from different threads
//!   concurrently, including in an external portfolio. This is pinned by
//!   `tests/threading_model.rs`.
//! * **Not safe for concurrent use of one instance.** Every mutating entry
//!   point takes `&mut self`, so the compiler rejects concurrent use of a
//!   single `Solver`; the standalone `nixie` CLI additionally uses process-
//!   level machinery (signal handlers, timeout supervision) and, like
//!   CaDiCaL's `App`, is neither thread-safe nor reentrant.
//! * **Asynchronous termination is cooperative cancellation, not parallel
//!   solving.** [`Solver::set_interrupt`] attaches a caller-owned
//!   `Arc<AtomicBool>`; another thread may set it to `true` at any moment,
//!   and the current `solve*` call abandons the search and returns
//!   [`SolverResult::Unknown`] – never a wrong verdict, and the instance
//!   remains usable once the caller clears the flag. The flag is checked at
//!   the pre-search entry gate and at the top of every CDCL loop iteration;
//!   preprocessing passes are propagation-budgeted, so cancellation latency
//!   is bounded. The flag is **caller-owned**: clearing it between `solve`
//!   calls is the caller's responsibility (CaDiCaL's `Terminator` has the
//!   same semantics).
//!
//! # Examples
//!
//! ## Basic SAT Solving
//!
//! ```
//! use nixie_sat::{Solver, SolverResult, Lit};
//!
//! let mut solver = Solver::new();
//!
//! // Create variables
//! let a = solver.new_var();
//! let b = solver.new_var();
//! let c = solver.new_var();
//!
//! // Add clause: a OR b
//! solver.add_clause([Lit::pos(a), Lit::pos(b)]);
//!
//! // Add clause: NOT a OR c
//! solver.add_clause([Lit::neg(a), Lit::pos(c)]);
//!
//! // Add clause: NOT b OR NOT c
//! solver.add_clause([Lit::neg(b), Lit::neg(c)]);
//!
//! match solver.solve() {
//!     SolverResult::Sat => tracing::info!("Satisfiable!"),
//!     SolverResult::Unsat => tracing::info!("Unsatisfiable!"),
//!     SolverResult::Unknown => tracing::info!("Unknown"),
//! }
//! ```
//!
//! ## Solving with Assumptions
//!
//! ```
//! use nixie_sat::{Solver, SolverResult, Lit};
//!
//! let mut solver = Solver::new();
//! let a = solver.new_var();
//! let b = solver.new_var();
//!
//! solver.add_clause([Lit::pos(a), Lit::pos(b)]);
//!
//! // Solve assuming a is false
//! let (result, _) = solver.solve_with_assumptions(&[Lit::neg(a)]);
//! assert_eq!(result, SolverResult::Sat); // b must be true
//! ```

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]
#![cfg_attr(not(feature = "std"), no_std)]
// Without `std`, every item whose only users are `std`-gated (file tracers,
// thread-backed passes, environment probes behind them) is unused by
// construction; the configuration is still compiled warning-clean otherwise.
#![cfg_attr(
    not(feature = "std"),
    allow(dead_code, unused_variables, unused_assignments, unused_mut)
)]
#![deny(unsafe_code)]
#![warn(missing_docs)]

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

// The crate root's own diagnostics print through the prelude's `eprintln!`
// (the real macro under `std`, a no-op without an OS).
#[cfg(not(feature = "std"))]
#[allow(unused_imports)]
use crate::prelude::eprintln;

// ======== Always-available modules (no_std compatible) ========
mod activity;
mod agility;
mod allsat;
mod assumptions;
mod asymmetric_branching;
mod autotuning;
mod backbone;
mod big;
mod cardinality;
mod cce;
mod chb;
mod chrono;
mod chronological_backtrack;
mod clause;
mod clause_maintenance;
pub mod clause_pool;
mod clause_size_manager;
#[cfg(feature = "clause-traffic")]
mod clause_traffic;
mod community;
mod community_partition;
mod config_presets;
mod cube;
mod distillation;
#[cfg(feature = "std")]
mod drat_inprocessing;
mod dynamic_lbd;
mod dynamic_subsumption;
mod els;
mod extended_resolution;
mod gate;
mod hyper_binary;
// Debug-net checkers: every production caller sits behind
// `#[cfg(debug_assertions)]` (see `Solver::debug_check_invariants`), so a
// release *lib* build has no callers and the module would be pure dead code
// there. Test builds keep it in both profiles – the invariant tests and the
// solver tests call the checkers directly.
mod env_flags;
#[cfg(any(debug_assertions, test))]
mod invariants;
/// The embedded sub-solver behind SAT sweeping (kissat `kitten.c`
/// port; see `solver/sweep.rs`). Compiled unconditionally: the sweeper
/// is default-off at runtime (`NIXIE_SWEEP`), not at compile time, so
/// the arm is a pure runtime toggle.
mod kitten;
mod literal;
mod lookahead;
mod lrb;
mod maxsat;
mod memory;
mod memory_opt;
mod ml_branching;
mod mut_trace;
mod occurrence;
pub mod preprocessing;
mod preprocessing_core;
mod recursive_minimization;
#[cfg(feature = "bcp-regions")]
mod region_stats;
#[cfg(feature = "std")]
pub mod relation_factor;
mod reluctant;
mod resolution_graph;
mod restart_model;
mod smoothed_lbd;
mod solver;
mod stabilization;
mod subsumption;
mod symmetry;
#[cfg(feature = "std")]
pub mod tactics;
mod trail;
mod trail_saving;
mod uip_strategies;
mod unsat_core;
mod vivification;
mod vmtf;
mod vmtf_queue;
mod vsids;
#[cfg(feature = "bcp-groups")]
mod watch_groups;
mod watched;
mod xor;

// ======== std-only modules ========
#[cfg(feature = "std")]
mod benchmark;
#[cfg(feature = "std")]
mod clause_exchange;
#[cfg(feature = "std")]
mod cube_solver;
#[cfg(feature = "std")]
mod dimacs;
#[cfg(feature = "std")]
pub mod parallel;
#[cfg(feature = "std")]
mod portfolio;
#[cfg(feature = "profiling")]
pub mod profiling;
mod proof;
#[cfg(feature = "std")]
mod stats_dashboard;

// ======== Always-available exports ========
pub use activity::{ActivityStats, ClauseActivityManager, VariableActivityManager};
pub use agility::{AgilityStats, AgilityTracker};
pub use allsat::{AllSatEnumerator, EnumerationConfig, EnumerationResult, EnumerationStats, Model};
pub use assumptions::{
    Assumption, AssumptionContext, AssumptionCoreMinimizer, AssumptionLevel, AssumptionStack,
    AssumptionStats,
};
pub use asymmetric_branching::{AsymmetricBranching, AsymmetricBranchingStats};
pub use autotuning::{
    Autotuner, AutotuningStats, Configuration, Parameter,
    PerformanceMetrics as TuningPerformanceMetrics, TuningStrategy,
};
pub use backbone::{BackboneAlgorithm, BackboneDetector, BackboneFilter, BackboneStats};
pub use big::{BigStats, BinaryImplicationGraph};
pub use cardinality::CardinalityEncoder;
pub use cce::{CceStats, CoveredClauseElimination};
pub use chronological_backtrack::{
    BacktrackDecision, ChronoBacktrackConfig, ChronoBacktrackEngine, ChronoBacktrackStats,
};
/// Matched-null switch for the probe-ranking experiment (see
/// `docs/studies/`): cached env probe, read once per process.
#[doc(hidden)]
pub fn probe_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_PROBE_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Opt-OUT for the root-sweep's retire half (cadical `collect.cpp`'s
/// satisfied-clause retirement at reduce time, permanence-guarded):
/// DEFAULT ON since the pass-8/9 root-cause work. `NIXIE_ROOT_SWEEP=0`
/// restores the pre-sweep behavior for A/B.
#[doc(hidden)]
pub fn root_sweep_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_ROOT_SWEEP").map_or(true, |v| v != "0"))
}

/// Sub-knob for the root sweep's STRIP half (falsified-literal removal):
/// `NIXIE_ROOT_SWEEP_STRIP=1`, default OFF - it answered wrong `unsat` on
/// two SAT corpus files (see the study); only its g2-slp win is behind it.
#[doc(hidden)]
pub fn root_sweep_strip_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_ROOT_SWEEP_STRIP").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// The kitten SAT-sweeping port (`nixie-sat/src/kitten.rs` +
/// `solver/sweep.rs`, kissat `kitten.c`/`sweep.c`): proves equivalences
/// and backbone units with an embedded sub-solver over bounded cone
/// environments. **Default ON** since the 2026-09-08 characterization
/// (10-seed paired differential: +35 solved at cap, 0 verdict
/// disagreements, conflicts 0.949x, wall 0.728x; ranking measured
/// neutral vs its matched null - see
/// `docs/studies/2026-09-08-kitten-sweep-port-calibration.md`).
/// `NIXIE_SWEEP=0` restores the pre-port default for A/B.
#[doc(hidden)]
pub fn kitten_sweep_enabled() -> bool {
    // Test override (thread-local so parallel tests can arm the pass
    // without the process-wide env OnceLock).
    #[cfg(test)]
    {
        if let Some(v) = crate::test_knobs::kitten_sweep_override() {
            return v;
        }
    }
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| crate::env::get("NIXIE_SWEEP").map_or(true, |v| v != "0"))
    }
    #[cfg(not(feature = "std"))]
    {
        true
    }
}

/// kissat `sweeprand` (default 0 → off): randomize the sweep's frontier
/// expansion order (`NIXIE_SWEEP_RAND=1`).
#[doc(hidden)]
pub fn kitten_sweep_rand_enabled() -> bool {
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_SWEEP_RAND").is_ok_and(|v| !v.is_empty() && v != "0")
        })
    }
    #[cfg(not(feature = "std"))]
    {
        false
    }
}

/// Whether kitten-based definition extraction arms the eliminator
/// (`NIXIE_DEFINITIONS=1`) – kissat's `definitions` option, port of
/// `definition.c` (`kissat_find_definition`). kissat defaults this on;
/// nixie defaults **off** until the arm clears the benchmarking
/// discipline (`docs/BENCHMARKING.md`) – the structural gate detectors
/// (equivalences/ands/if-then-else) that front-run the kitten in kissat
/// are not ported, so every candidate pays one bounded kitten solve
/// (≤ `definitionticks` = 1e6 ticks, ≤ 64 M ticks per elimination phase).
#[doc(hidden)]
pub fn definitions_enabled() -> bool {
    #[cfg(test)]
    {
        if let Some(v) = crate::test_knobs::definitions_override() {
            return v;
        }
    }
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_DEFINITIONS").is_ok_and(|v| !v.is_empty() && v != "0")
        })
    }
    #[cfg(not(feature = "std"))]
    {
        false
    }
}

/// Matched null for the sweep's candidate ranking (`NIXIE_SWEEP_NULL=1`):
/// identical machinery, budgets and candidate *set*, with the ranking
/// scrambled by a deterministic hash of the variable index. Report
/// treatment/null ratios, never treatment/base (see BENCHMARKING.md).
#[doc(hidden)]
pub fn kitten_sweep_null_enabled() -> bool {
    #[cfg(test)]
    {
        if let Some(v) = crate::test_knobs::kitten_sweep_null_override() {
            return v;
        }
    }
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_SWEEP_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
        })
    }
    #[cfg(not(feature = "std"))]
    {
        false
    }
}

/// Sweep round effort override in per-mille of the round window
/// (`NIXIE_SWEEP_EFFORT`). Default **400** – the 2026-09-08 effort
/// calibration: at kissat's nominal 100 ‰ our sweep was budget-starved
/// relative to the reference (53 equivalences / 948 k kitten ticks on
/// 6s167 vs kissat's 162 / 3.5 M – our window currency is propagations,
/// not ticks). 400 ‰ matches kissat's absolute price where the sweep
/// finds content, and the yield-delay feedback (kissat `delays.sweep`)
/// keeps inert files BELOW the 100 ‰ total cost (qwh: 6 firing rounds,
/// 6.5 M ticks vs 26 rounds / 7.9 M at the old default). Standing
/// differential at 400+delay: 363/540 solved vs 351 (100 ‰) vs 316
/// (base), 0 verdict disagreements, conflicts geomean 1.000 vs 100 ‰,
/// wall 0.908×.
#[doc(hidden)]
pub fn kitten_sweep_effort_permille() -> u64 {
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<u64> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_SWEEP_EFFORT")
                .ok()
                .and_then(|v| v.trim().parse::<u64>().ok())
                .unwrap_or(400)
                .min(10_000)
        })
    }
    #[cfg(not(feature = "std"))]
    {
        400
    }
}

/// Per-round sweep telemetry (`NIXIE_SWEEP_TRACE=1`): one stderr line
/// per round (scheduled/swept/equivalences/units/ticks/budget).
#[doc(hidden)]
pub fn kitten_sweep_trace_enabled() -> bool {
    #[cfg(feature = "std")]
    {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_SWEEP_TRACE").is_ok_and(|v| !v.is_empty() && v != "0")
        })
    }
    #[cfg(not(feature = "std"))]
    {
        false
    }
}

/// Thread-local test overrides for the sweep env knobs (the env flags
/// are process-wide `OnceLock`s, which parallel tests cannot isolate;
/// unit tests set these instead).
#[cfg(test)]
#[doc(hidden)]
pub(crate) mod test_knobs {
    use std::cell::Cell;

    thread_local! {
        static SWEEP: Cell<Option<bool>> = const { Cell::new(None) };
        static SWEEP_NULL: Cell<Option<bool>> = const { Cell::new(None) };
        static DEFINITIONS: Cell<Option<bool>> = const { Cell::new(None) };
        static SSR_BIN: Cell<Option<bool>> = const { Cell::new(None) };
        static ELS_PRE: Cell<Option<bool>> = const { Cell::new(None) };
        static FOLD_SKIP: Cell<Option<(bool, u64)>> = const { Cell::new(None) };
        static GATE_SUB: Cell<Option<bool>> = const { Cell::new(None) };
        static GATE_SUB_MIN: Cell<Option<usize>> = const { Cell::new(None) };
    }

    pub(crate) fn set_kitten_sweep(v: Option<bool>) {
        SWEEP.with(|c| c.set(v));
    }

    pub(crate) fn set_definitions(v: Option<bool>) {
        DEFINITIONS.with(|c| c.set(v));
    }

    pub(crate) fn definitions_override() -> Option<bool> {
        DEFINITIONS.with(Cell::get)
    }

    pub(crate) fn kitten_sweep_override() -> Option<bool> {
        SWEEP.with(Cell::get)
    }

    pub(crate) fn set_kitten_sweep_null(v: Option<bool>) {
        SWEEP_NULL.with(|c| c.set(v));
    }

    pub(crate) fn kitten_sweep_null_override() -> Option<bool> {
        SWEEP_NULL.with(Cell::get)
    }

    pub(crate) fn set_ssr_binaries(v: Option<bool>) {
        SSR_BIN.with(|c| c.set(v));
    }

    pub(crate) fn ssr_binaries_override() -> Option<bool> {
        SSR_BIN.with(Cell::get)
    }

    pub(crate) fn set_els_presearch(v: Option<bool>) {
        ELS_PRE.with(|c| c.set(v));
    }

    pub(crate) fn els_presearch_override() -> Option<bool> {
        ELS_PRE.with(Cell::get)
    }

    /// Test override for [`crate::gate_subsume_enabled`].
    pub(crate) fn set_gate_subsume(v: Option<bool>) {
        GATE_SUB.with(|c| c.set(v));
    }

    pub(crate) fn gate_subsume_override() -> Option<bool> {
        GATE_SUB.with(Cell::get)
    }

    /// Test override for [`crate::gate_subsume_min_candidates`].
    pub(crate) fn set_gate_subsume_min(v: Option<usize>) {
        GATE_SUB_MIN.with(|c| c.set(v));
    }

    pub(crate) fn gate_subsume_min_override() -> Option<usize> {
        GATE_SUB_MIN.with(Cell::get)
    }

    /// Test override for [`crate::fold_bve_skip_policy`]: `Some((armed,
    /// pct))` replaces the env; `None` restores env-derived behavior.
    pub(crate) fn set_fold_bve_skip(v: Option<(bool, u64)>) {
        FOLD_SKIP.with(|c| c.set(v));
    }

    pub(crate) fn fold_bve_skip_override() -> Option<(bool, u64)> {
        FOLD_SKIP.with(Cell::get)
    }
}

/// A/B switch for the walk-objective fixed-literal study (see the
/// zero-broken section of `docs/studies/2026-08-30-analyze-quadratics.md`):
/// when set, the walk's objective strips fixed-false literals from
/// participating clauses instead of excluding those clauses (cadical
/// walk-objective parity after garbage collection).  Default OFF – the
/// multi-seed verdict was chaos-shaped with deep regressions.
#[doc(hidden)]
pub fn walk_strip_fixed_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_WALK_STRIP_FIXED").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched-null switch for the walk-warmup study
/// (`docs/studies/2026-09-06-walk-warmup-study.md`): when set, the warmup
/// pass runs identically but inverts every phase bit it writes – the same
/// full-array rewrite at the same schedule with no propagation-derived
/// information. Consumes no RNG draws, so the treatment/null arms keep
/// identical random streams.
#[doc(hidden)]
pub fn warmup_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_WARMUP_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched-null switch for the analysis-walk-glue restart-EMA experiment
/// (see `docs/studies/`): when set, the restart EMAs receive the *previous*
/// conflict's walk glue instead of the current one – same distribution,
/// same timing, no current-conflict information.
#[doc(hidden)]
pub fn glue_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG
        .get_or_init(|| crate::env::get("NIXIE_GLUE_NULL").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// A/B switch for the walk-glue restart-EMA port: when set, the EMAs keep
/// receiving the pre-port input (the stored clause's LBD).  Used by the seed
/// study to attribute the restart-cadence effect (see `docs/studies/`).
#[doc(hidden)]
pub fn glue_legacy_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_GLUE_LEGACY").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched-null switch for the chronological trail-reuse port: when set,
/// the best-variable scan over the discarded region uses a scrambled bump
/// key (same scan, same work, no selection semantics).
#[doc(hidden)]
pub fn chrono_reuse_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_CHRONOREUSE_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched-null switch for the clause-shrinking experiment (see
/// `docs/studies/`): when set, the full shrink walk runs (same work, same
/// side effects) but its result is discarded and the plain recursive
/// minimizer produces the stored clause – isolating the semantic content of
/// block-UIP shrinking from its cost and trajectory reshuffling.
/// Reduce used-shield (cadical `reduce.cpp` parity port): shield
/// recently-used learned clauses from tier-percentage deletion.
/// **Default OFF** – corpus-negative in screening (23 vs 25 solved on a
/// 60-file satcomp sample, 0 verdict mismatches; our tier promotions
/// already reward use, so the shield over-retains under the
/// tier-percentage policy).  `NIXIE_REDUCE_USED_SHIELD=1` enables for A/B
/// (see the standing-gap study's reduction-anomaly section).
#[doc(hidden)]
pub fn reduce_used_shield_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_REDUCE_USED_SHIELD").is_ok_and(|v| v != "0"))
}

/// Cached `NIXIE_VIVIFY_OTF=0` (disable on-the-fly vivify subsumption).
/// OnceLock: this is checked per subsumption candidate during vivify
/// rounds – an uncached `env::var` there measured as double-digit
/// percentages of runtime in `getenv` (profiled 2026-08-21, noL).
#[doc(hidden)]
pub fn vivify_otf_disabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_VIVIFY_OTF").as_deref() == Ok("0"))
}

/// Cached `NIXIE_VIVIFY_TRACE` (per-round vivify diagnostics print).
#[doc(hidden)]
pub fn vivify_trace_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_VIVIFY_TRACE").is_ok())
}

/// Cached `NIXIE_NOPROMOTE` (keep learned clauses out of original-slot
/// promotion).  Checked per learned-clause subsumption event.
#[doc(hidden)]
pub fn nopromote_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_NOPROMOTE").is_ok())
}

#[doc(hidden)]
pub fn shrink_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_SHRINK_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Treatment switch for the cadical `bump_variable` mode-gating port (see
/// `docs/studies/2026-08-sat-mode-gated-bumping.md`): when set, conflict
/// bumps reach only the *active* mode's decision structure – scores
/// (VSIDS/EVSIDS) in stable mode, the VMTF queue in focused mode – exactly
/// like `Internal::bump_variable`'s `if (use_scores ())` split. The default
/// (unset) keeps the historical double-maintenance: both structures are
/// bumped on every conflict regardless of mode.
#[doc(hidden)]
pub fn bump_mode_gate_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_BUMP_MODE_GATE").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched null for [`bump_mode_gate_enabled`]: same structural change (the
/// inactive structure stops receiving the analyzed variables), but in stable
/// mode the score bumps go to a **randomly chosen** variable set of the same
/// size instead of the conflict-analyzed ones – identical work, identical
/// perturbation, no signal. Focused-mode behavior matches the treatment
/// (queue-only). If treatment beats this null, the win is attributable to
/// delivering the real analysis signal through one structure, not to the
/// removal of double-maintenance overhead or to trajectory reshuffling.
#[doc(hidden)]
pub fn bump_mode_gate_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_BUMP_MODE_GATE_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Treatment switch for the kissat-shaped retention arm
/// (`NIXIE_KISSAT_REDUCE`, follow-up #3 of
/// `docs/studies/2026-09-07-inproc-effort-schedule.md`): rides the cadical
/// reduce port's schedule/candidate machinery with kissat's two structural
/// deltas – dynamic usage-quantile tier bounds (`tier1`/`tier2` at the 50 %/
/// 90 % points of the per-mode used-by-glue histogram, kissat `tiers.c`) and
/// a deletion fraction growing 50 %→90 % with the reduction count (kissat
/// `reducelow`/`reducehigh`). Fixed 2/6 glue bounds and the flat 75 % target
/// otherwise. Not a retention-*signal* change (those were measured null in
/// the 2026-09-02 studies): a retention-*shape* change.
#[doc(hidden)]
pub fn kissat_reduce_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_KISSAT_REDUCE").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Treatment switch for the cadical `reduce.cpp` port (see
/// `docs/studies/2026-08-sat-cadical-reduce.md`): schedule-driven clause-database
/// reduction (first at conflict 300, then `reduceint * sqrt(conflicts)`
/// apart) with glue/used-tiered retention, replacing the fixed-12000-conflict
/// tier-percentage reduce.
#[doc(hidden)]
pub fn cadical_reduce_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_CADICAL_REDUCE").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched null for [`cadical_reduce_enabled`]: identical trigger schedule
/// and identical deletion counts, but the clauses to delete are drawn
/// uniformly at random instead of by glue/size/used ranking – same
/// perturbation, no retention semantics.
#[doc(hidden)]
pub fn cadical_reduce_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_CADICAL_REDUCE_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Adaptive retention arm (`NIXIE_REDUCE_ADAPT=1`, see
/// `docs/studies/2026-09-02-adaptive-retention.md`): rank reduce
/// candidates by usage only when the glue signal is uninformative over
/// the candidate set (best-glue quartile no more used than the worst-glue
/// quartile). Pairs with [`reduce_adapt_null_enabled`] as its inverted
/// matched null. Default off.
#[doc(hidden)]
pub fn reduce_adapt_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_REDUCE_ADAPT").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Inverted matched null for [`reduce_adapt_enabled`]: the same signal
/// computation and firing, the opposite ranking choice.
#[doc(hidden)]
pub fn reduce_adapt_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_REDUCE_ADAPT_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Retention-signal study arm (`NIXIE_REDUCE_BY_USED=1`, see
/// `docs/studies/2026-09-02-retention-signal.md`): rank reduce candidates
/// least-used-first instead of worst-glue-first. Same schedule, counts and
/// tier protection; pairs with `NIXIE_CADICAL_REDUCE_NULL` as its matched
/// null. Default off.
#[doc(hidden)]
pub fn reduce_by_used_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_REDUCE_BY_USED").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Clause-arena compaction (standing-gap lever 1,
/// `docs/studies/2026-09-01-standing-vs-kissat-gap-decomposition.md`):
/// ON by default. `NIXIE_NO_ARENA_COMPACT=1` disables – the A/B switch for
/// measuring the reclamation (the operation is trajectory-neutral by
/// construction, so no matched null is needed; the switch exists for RSS
/// before/after and emergency use).
#[doc(hidden)]
pub fn arena_compact_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        !crate::env::get("NIXIE_NO_ARENA_COMPACT").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Treatment switch for the cadical `stabilizing ()` schedule port (see
/// `docs/studies/2026-08-sat-stabilize-schedule.md`): the first
/// focused/stable switch fires at `stabilizeinit` (1000) **conflicts**; the
/// increment is then *measured* as phase 1's consumed ticks, and each later
/// phase lasts `inc x stabphases^2` ticks. Replaces the historical fixed
/// `stabilize_base`-ticks schedule whose quadratic constant never adapts.
#[doc(hidden)]
pub fn stab_faithful_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_STAB_FAITHFUL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Matched null for [`stab_faithful_enabled`]: identical set of phase lengths
/// (the same `inc x k^2` values), applied in a pseudo-randomly shuffled order
/// – same perturbation magnitude and phase-count distribution, no monotone
/// growth semantics.
#[doc(hidden)]
pub fn stab_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG
        .get_or_init(|| crate::env::get("NIXIE_STAB_NULL").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// The tiered per-mode schedule arm (`NIXIE_TIERED=1`): the kissat-shaped
/// mode/restart/rephase system of `docs/studies/2026-09-12-tiered-schedule-port.md`.
/// Conflict-budgeted focused phases (1e3 x count x log10(count+9)^4),
/// tick-budgeted stable phases (previous focused phase's ticks), no EMA swap
/// on switches, growing min-gap on focused Glucose restarts, stable-only
/// rephase with the (best, walk, inverted, best, walk, original) schedule and
/// target-phase resets. Default off = bit-identical trajectories.
#[doc(hidden)]
pub fn tiered_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_TIERED").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// Analyze-time on-the-fly clause strengthening (`NIXIE_OTFS=1`): when the
/// accumulated 1-UIP resolvent is smaller than the antecedent being
/// resolved, the antecedent is rewritten in place with its pivot literal and
/// level-0-falsified literals dropped (self-subsumption against the partial
/// resolvent – every model of the formula satisfies the strengthened clause)
/// and the analysis restarts from it (cadical `analyze.cpp` OTFS, 1.9
/// events/conflict on circuit_64in64out per the 2026-09-12 amplitude
/// diagnosis). Skipped entirely while a proof (DRAT/LRAT) is attached: the
/// pivot drop is justified by resolution against the in-flight resolvent,
/// which a hint-less checker cannot replay. Default off = bit-identical.
#[doc(hidden)]
pub fn otfs_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_OTFS").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// Structural AND-gate recognition during elimination (`NIXIE_AND_GATES=1`):
/// cadical `gates.cpp::find_and_gate` (SATeLite SAT'05) – the pivot is
/// defined by `g ↔ x1∧…∧xk` when its occurrence lists contain the sides
/// `(¬g ∨ xi)` and the base `(g ∨ ¬x1 ∨ … ∨ ¬xk)`; gate-defined variables
/// eliminate through the restricted g×a + g×g resolvent products (a×a is
/// entailed), so far more of them pass the elimination bound. Default off
/// = bit-identical.
/// Eager subsumption of recently learned clauses (`NIXIE_EAGER_SUB=1`):
/// cadical `analyze.cpp::eagerly_subsume_recently_learned_clauses` (default
/// ON there) – after each conflict, walk the learned clauses newest-first
/// for at most `eagersubsumelim = 20` candidates and retire any subsumed by
/// the fresh driving clause. Learned-by-learned only, constant cost.
/// Default off = bit-identical.
#[doc(hidden)]
pub fn eager_sub_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG
        .get_or_init(|| crate::env::get("NIXIE_EAGER_SUB").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// Subsume fixpoint in the elimination phase (`NIXIE_ELIM_SUBFIX=1`):
/// cadical `elim()` forces a full subsume PHASE (rounds until nothing
/// changes) before eliminating when none ran since the last phase; we run
/// a single round. Repeated rounds mine the strengthening cascade – each
/// strengthened clause both subsumes more and re-marks its variables as
/// elimination candidates (the phase-feeder for the starved later
/// phases). Bounded at 8 rounds. Default off = bit-identical.
#[doc(hidden)]
pub fn elim_subfix_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_ELIM_SUBFIX").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// BVE-after-fold skip policy (`NIXIE_FOLD_BVE_SKIP=1`, threshold percent
/// `NIXIE_FOLD_BVE_SKIP_PCT`, default 25): when the pre-search ELS
/// fixpoint (`NIXIE_ELS_PRESEARCH`) retired at least the threshold share
/// of the originals it started from, the unconditional phase-1 elimination
/// is consumed without running (`try_scheduled_elimination` →
/// `skip_elim_phase_one`) – on gate-dense families the phase's mass
/// resolution re-entangles what the fold untangled (bv_ILA: 355K conflicts
/// with the phase vs 155-172K without any BVE on the same folded formula;
/// `docs/studies/2026-09-18-ssr-binaries.md` §4-5). Default off =
/// bit-identical. Returns `(armed, pct)`.
#[doc(hidden)]
#[cfg(test)]
pub fn fold_bve_skip_policy() -> (bool, u64) {
    if let Some(over) = crate::test_knobs::fold_bve_skip_override() {
        return over;
    }
    fold_bve_skip_policy_from_env()
}

/// Env-only variant; the cfg(test) twin additionally consults the
/// `test_knobs` override first.
#[cfg(not(test))]
pub fn fold_bve_skip_policy() -> (bool, u64) {
    fold_bve_skip_policy_from_env()
}

fn fold_bve_skip_policy_from_env() -> (bool, u64) {
    use crate::prelude::OnceLock;
    static POLICY: OnceLock<(bool, u64)> = OnceLock::new();
    #[cfg(feature = "std")]
    {
        *POLICY.get_or_init(|| {
            let armed = crate::env::get("NIXIE_FOLD_BVE_SKIP")
                .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
            let pct = crate::env::get("NIXIE_FOLD_BVE_SKIP_PCT")
                .ok()
                .and_then(|v| v.parse::<u64>().ok())
                .unwrap_or(25)
                .min(100);
            (armed, pct)
        })
    }
    #[cfg(not(feature = "std"))]
    {
        (false, 25)
    }
}

pub(crate) const GATE_SUBSUME_MIN_CANDIDATES: usize = 64;

/// Default candidate-volume floor for the gate-subsumption pass
/// (`NIXIE_GATE_SUBSUME_MIN` overrides at runtime; the test knob too).
/// Below the floor the pass skips entirely – measured rationale
/// (2026-09-21): the pass's value tracks its retirement volume (WS
/// retires 510/round and wins 5.3×; frb retires zero – its win is the
/// fold's; Carry_Bits_Fast retires 1-3/round and pays 2.2×: micro-rounds
/// are pure trajectory perturbation with no structural payoff).
#[cfg(test)]
#[doc(hidden)]
pub fn gate_subsume_min_candidates() -> usize {
    if let Some(over) = crate::test_knobs::gate_subsume_min_override() {
        return over;
    }
    gate_subsume_min_from_env()
}

/// Env-only variant; the cfg(test) twin consults the `test_knobs`
/// override first.
#[cfg(not(test))]
#[doc(hidden)]
pub fn gate_subsume_min_candidates() -> usize {
    gate_subsume_min_from_env()
}

fn gate_subsume_min_from_env() -> usize {
    use crate::prelude::OnceLock;
    static FLOOR: OnceLock<usize> = OnceLock::new();
    #[cfg(feature = "std")]
    {
        *FLOOR.get_or_init(|| {
            crate::env::get("NIXIE_GATE_SUBSUME_MIN")
                .ok()
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(crate::GATE_SUBSUME_MIN_CANDIDATES)
        })
    }
    #[cfg(not(feature = "std"))]
    {
        crate::GATE_SUBSUME_MIN_CANDIDATES
    }
}

#[cfg(test)]
#[doc(hidden)]
pub fn gate_subsume_enabled() -> bool {
    if let Some(over) = crate::test_knobs::gate_subsume_override() {
        return over;
    }
    gate_subsume_enabled_from_env()
}

/// Env-only variant; the cfg(test) twin consults the `test_knobs`
/// override first.
#[cfg(not(test))]
#[doc(hidden)]
pub fn gate_subsume_enabled() -> bool {
    gate_subsume_enabled_from_env()
}

fn gate_subsume_enabled_from_env() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    #[cfg(feature = "std")]
    {
        // DEFAULT ON since the 2026-09-21 par-2 flip (the composed stack,
        // with its volume floor; NIXIE_GATE_SUBSUME=0 opts out).
        *FLAG.get_or_init(|| {
            !crate::env::get("NIXIE_GATE_SUBSUME")
                .is_ok_and(|v| v == "0" || v.eq_ignore_ascii_case("false"))
        })
    }
    #[cfg(not(feature = "std"))]
    {
        false
    }
}

#[doc(hidden)]
pub fn and_gates_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG
        .get_or_init(|| crate::env::get("NIXIE_AND_GATES").is_ok_and(|v| !v.is_empty() && v != "0"))
}

/// Matched null for [`tiered_enabled`] (`NIXIE_TIERED_NULL=1`, implies the
/// arm): the phase schedule runs exactly as the treatment, but each phase's
/// policy set (restart rule, rephase eligibility, target consult, branching
/// heap) is assigned by a PRNG coin at the phase boundary instead of the
/// alternation - same policies, same phase count, same magnitudes, no
/// mode-coupling information.
#[doc(hidden)]
pub fn tiered_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_TIERED_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Diagnostics (`NIXIE_REASON_STATS`): BCP propagation counts split by whether
/// the reason clause was learned or original. Process-global atomics so the
/// stats harness can read them after `solve()`; diagnostic-only.
#[doc(hidden)]
pub static DIAG_REASON_LEARNED: core::sync::atomic::AtomicU64 =
    core::sync::atomic::AtomicU64::new(0);
#[doc(hidden)]
pub static DIAG_REASON_ORIGINAL: core::sync::atomic::AtomicU64 =
    core::sync::atomic::AtomicU64::new(0);
/// Diagnostics (`NIXIE_VMTF_SCAN=1` arms the counter): total linked-list steps
/// walked by `VMTF::next_decision` picks. Divide by decision count for the
/// mean scan length per decision – a growing value indicates search-pointer
/// stagnation.
#[doc(hidden)]
pub static DIAG_VMTF_SCAN: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Diagnostics (`NIXIE_BCP_STATS=1` arms all of these): per-event BCP
/// anatomy counters used by the throughput studies.
#[doc(hidden)]
pub mod diag_bcp {
    #[cfg(not(feature = "std"))]
    #[allow(unused_imports)]
    use crate::prelude::eprintln;

    use core::sync::atomic::{AtomicU64, Ordering};
    macro_rules! bcp_diag {
        ($name:ident, $doc:literal) => {
            #[doc = $doc]
            pub static $name: AtomicU64 = AtomicU64::new(0);
        };
    }
    bcp_diag!(LITS, "propagated literals dequeued");
    bcp_diag!(BIG_LISTS, "literals whose BIG list was non-empty");
    bcp_diag!(BIG_EDGES, "BIG edges iterated");
    bcp_diag!(BIG_PROPS, "BIG-edge propagations");
    bcp_diag!(BIG_CONFLICTS, "BIG-edge conflicts");
    bcp_diag!(VISITS, "watch-list entries visited");
    bcp_diag!(DELETED_SKIPS, "visits skipped as deleted clauses");
    bcp_diag!(MISS_VISITS, "visits that dereferenced the arena");
    bcp_diag!(SATISFIED_FIRST, "miss visits with first watch true");
    bcp_diag!(SATISFIED_REPL, "miss visits parked on satisfied repl");
    bcp_diag!(MOVED, "miss visits that moved the watch");
    bcp_diag!(UNIT, "miss visits that propagated a unit");
    bcp_diag!(CONFLICTS, "miss visits that hit a conflict");
    bcp_diag!(SWAPS, "clause literal swaps (0/1 normalize)");
    /// Blocker hits are *derived* (`visits - deleted - miss`): every visited
    /// entry resolves to exactly one of the three, so counting them inline
    /// (a per-visit branch on the hottest path) buys nothing.
    /// Conflict-analysis anatomy (same gating; sizes the analyze-side
    /// levers the 2026-09-07 throughput study names).
    pub mod analysis {
        #[cfg(not(feature = "std"))]
        #[allow(unused_imports)]
        use super::eprintln;

        use core::sync::atomic::{AtomicU64, Ordering};
        macro_rules! an_diag {
            ($name:ident, $doc:literal) => {
                #[doc = $doc]
                pub static $name: AtomicU64 = AtomicU64::new(0);
            };
        }
        an_diag!(CONFLICTS_ANALYZED, "analyze() calls");
        an_diag!(BUMP_N, "sum of vars_to_bump lengths");
        an_diag!(BUMP_N_MAX, "max vars_to_bump length");
        an_diag!(BUMP_SORT_LARGE, "bump sorts over the insertion limit");
        an_diag!(SHRINK_SORT_N, "sum of shrink-sorted literal counts");
        an_diag!(CLASSIFY_CALLS, "minimize_classify calls");
        an_diag!(CLASSIFY_EARLY_TRUE, "classify early-true returns");
        an_diag!(CLASSIFY_EARLY_FALSE, "classify early-false returns");
        an_diag!(WALK_CHILD_STEPS, "minimizer child-iteration steps");
        pub fn dump() {
            let g = |a: &AtomicU64| a.load(Ordering::Relaxed);
            tracing::debug!(
                "ana: conflicts={} bump_n={} bump_max={} bump_large={} shrink_n={} \
classify={} cl_true={} cl_false={} walk_children={}",
                g(&CONFLICTS_ANALYZED),
                g(&BUMP_N),
                g(&BUMP_N_MAX),
                g(&BUMP_SORT_LARGE),
                g(&SHRINK_SORT_N),
                g(&CLASSIFY_CALLS),
                g(&CLASSIFY_EARLY_TRUE),
                g(&CLASSIFY_EARLY_FALSE),
                g(&WALK_CHILD_STEPS),
            );
        }
    }
    pub fn dump() {
        let g = |a: &AtomicU64| a.load(Ordering::Relaxed);
        let hits = g(&VISITS) - g(&DELETED_SKIPS) - g(&MISS_VISITS);
        tracing::debug!(
            "bcp: lits={} big_lists={} big_edges={} big_props={} big_conf={} \
visits={} hits={} del={} miss={} sat1={} satr={} moved={} unit={} conf={} swaps={}",
            g(&LITS),
            g(&BIG_LISTS),
            g(&BIG_EDGES),
            g(&BIG_PROPS),
            g(&BIG_CONFLICTS),
            g(&VISITS),
            hits,
            g(&DELETED_SKIPS),
            g(&MISS_VISITS),
            g(&SATISFIED_FIRST),
            g(&SATISFIED_REPL),
            g(&MOVED),
            g(&UNIT),
            g(&CONFLICTS),
            g(&SWAPS),
        );
        analysis::dump();
    }
    pub fn enabled() -> bool {
        use crate::prelude::OnceLock;
        static FLAG: OnceLock<bool> = OnceLock::new();
        *FLAG.get_or_init(|| {
            crate::env::get("NIXIE_BCP_STATS").is_ok_and(|v| !v.is_empty() && v != "0")
        })
    }
}

/// T1 stall-restart multiplier (`NIXIE_RESTART_STALL=<k>`): when armed, a
/// focused-mode restart also fires if the gap since the last restart
/// exceeds `k`× the recent restart-gap EMA (floor 200 conflicts) – the
/// cadical Glucose trigger has no max-gap fallback, so a uniform-huge glue
/// stream silences it (2026-09-07 tier-1 diagnosis). Diagnostic study arm;
/// unset by default.
#[doc(hidden)]
pub fn restart_stall_multiplier() -> Option<f64> {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<Option<f64>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_RESTART_STALL")
            .ok()
            .and_then(|v| v.trim().parse::<f64>().ok())
            .filter(|k| *k > 0.0)
    })
}

/// Max-gap fallback arm (`NIXIE_RESTART_MAXGAP=<n>`): a focused-mode
/// restart also fires when the gap since the last restart reaches `n`
/// conflicts – the MiniSAT-lineage restart floor the Glucose condition
/// lacks. Simpler than the stall trigger (no EMA); the T1 study's proper
/// null measured the generic-cadence share of the tail effect at 1.26×
/// with effective thresholds in the 200–800 range, and the max-gap matrix
/// (2026-09-07 campaign) found the operating point at 1000: tail geomean
/// 1.46× – equal to the stall trigger – with a better per-file profile
/// (worker_550 2.18×, 6s167 0.99×). Default off; see the study for the
/// no-flip differential.
/// Drought-gated max-gap floor (`NIXIE_RESTART_DROUGHT_MAXGAP=<n>`; config
/// field `restart_drought_maxgap` for portfolio arms).  Fires the flat
/// restart floor at `n` conflicts **only while the fast glue EMA exceeds
/// the drought glue gate (fast glue EMA above 100)** – the uniform-huge-glue
/// signature of the restart-drought class.  Measured separation
/// (2026-09-11 conflicts program): avg learned LBD 762 (worker_550) and
/// 224 (qwh) on the class the floor fixes, ≤26 on every file the ungated
/// floor hurts (noL 21, mdp 15, rbsat 10, 6s167 11).  Inert by
/// construction off the class; default off.
#[doc(hidden)]
pub fn restart_drought_maxgap() -> Option<u64> {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<Option<u64>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_RESTART_DROUGHT_MAXGAP")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|n| *n > 0)
    })
}

#[doc(hidden)]
pub fn restart_maxgap() -> Option<u64> {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<Option<u64>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_RESTART_MAXGAP")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|n| *n > 0)
    })
}

/// T1 matched-null arm (`NIXIE_RESTART_STALL_NULL=1`, implies the
/// treatment machinery with the multiplier from
/// [`restart_stall_multiplier`], default 8 when only the null flag is set):
/// the stall threshold is computed from a pseudo-randomly *reordered*
/// history of the same restart gaps – same physical trigger, same gap
/// magnitudes and window, no current-stall information
/// (docs/studies/2026-09-07-throughput-campaign.md, T1).
#[doc(hidden)]
pub fn restart_stall_null_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_RESTART_STALL_NULL").is_ok_and(|v| !v.is_empty() && v != "0")
    })
}

/// Gate for [`DIAG_VMTF_SCAN`] accumulation (`NIXIE_VMTF_SCAN=1`).
#[doc(hidden)]
pub fn vmtf_scan_enabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG
        .get_or_init(|| crate::env::get("NIXIE_VMTF_SCAN").is_ok_and(|v| !v.is_empty() && v != "0"))
}

pub use clause::{Clause, ClauseDatabase, ClauseDatabaseStats, ClauseId, ClauseTier};
pub use clause_maintenance::{ClauseMaintenance, MaintenanceStats};
pub use clause_size_manager::{ClauseSizeManager, SizeAdjustmentStrategy, SizeManagerStats};
pub use community::{
    Communities, CommunityOrdering, CommunityStats, LouvainDetector, VariableIncidenceGraph,
};
pub use community_partition::{CommunityPartition, PartitionStats};
pub use config_presets::ConfigPreset;
pub use cube::{Cube, CubeConfig, CubeGenerator, CubeResult, CubeSplittingStrategy, CubeStats};
pub use distillation::{Distillation, DistillationStats};
#[cfg(feature = "std")]
pub use drat_inprocessing::{DratInprocessingConfig, DratInprocessingStats, DratInprocessor};
pub use dynamic_lbd::{DynamicLbdManager, DynamicLbdStats};
pub use dynamic_subsumption::{
    DynamicSubsumption, SubsumptionConfig as DynamicSubsumptionConfig, SubsumptionResult,
    SubsumptionStats as DynamicSubsumptionStats,
};
pub use els::{ElsStats, EquivalentLiteralSubstitution};
pub use extended_resolution::{ClauseSubstitution, ExtendedResolution, Extension, ExtensionType};
pub use gate::{GateDetector, GateStats, GateType};
pub use hyper_binary::{HbrResult, HyperBinaryResolver, HyperBinaryStats};
pub use literal::{LBool, Lit, Var};
pub use lookahead::{LookaheadBranching, LookaheadHeuristic, LookaheadStats};
pub use maxsat::{MaxSatClause, MaxSatConfig, MaxSatResult, MaxSatSolver, MaxSatStats, Weight};
pub use memory::{ClauseArena, ClauseRef, MemoryStats};
pub use memory_opt::{MemoryAction, MemoryOptStats, MemoryOptimizer, SizeClass};
pub use ml_branching::{MLBranching, MLBranchingConfig, MLBranchingStats};
pub use occurrence::{OccurrenceList, OccurrenceStats};
pub use preprocessing_core::Preprocessor;
pub use recursive_minimization::{RecursiveMinStats, RecursiveMinimizer};
pub use reluctant::{ReluctantDoubling, ReluctantStats};
pub use resolution_graph::{
    GraphStats as ResolutionGraphStats, ResolutionAnalyzer, ResolutionGraph, ResolutionNode,
};
pub use smoothed_lbd::{SmoothedLbdStats, SmoothedLbdTracker};
#[cfg(feature = "bcp-work")]
pub use solver::PropagationWork;
pub use solver::{
    BoxedBranchingHeuristic, BranchingHeuristic, RestartStrategy, Solver, SolverConfig,
    SolverError, SolverResult, SolverStats, TheoryCallback, TheoryCheckResult, boxed_heuristic,
};
pub use stabilization::{
    SearchMode, StabilizationConfig, StabilizationManager, StabilizationStats,
};
pub use subsumption::{SubsumptionChecker, SubsumptionStats};
pub use symmetry::{
    AutomorphismDetector, MatrixSymmetry, Permutation, SymmetryBreaker, SymmetryBreakingMethod,
    SymmetryGroup,
};
#[cfg(feature = "std")]
pub use tactics::{CubeImproveTactic, SymmetryBreakTactic};
pub use trail::{Reason, Trail};
pub use trail_saving::{SavedTrail, TrailSavingManager, TrailSavingStats};
pub use uip_strategies::{UipAnalysisResult, UipAnalyzer, UipConfig, UipStats, UipStrategy};
pub use unsat_core::UnsatCore;
pub use vivification::{Vivification, VivificationStats};
pub use vmtf::{VMTF, VmtfStats};
pub use vmtf_queue::{VmtfBumpQueue, VmtfBumpStats};
pub use xor::{
    GF2Matrix, GF2Row, PropagateResult, XorAddResult, XorClause, XorClauseId, XorConstraint,
    XorDetector, XorManager, XorPropagator, XorPropagatorStats, XorStrengthening, XorSubsumption,
};

// ======== std-only exports ========
#[cfg(feature = "std")]
pub use benchmark::{BenchmarkHarness, BenchmarkResult};
#[cfg(feature = "std")]
pub use clause_exchange::{ClauseExchangeBuffer, ExchangeConfig, ExchangeStats, SharedClause};
#[cfg(feature = "std")]
pub use cube_solver::{
    CubeAndConquer, CubeSolveResult, CubeSolverConfig, CubeSolverStats, ParallelCubeSolver,
};
#[cfg(feature = "std")]
pub use dimacs::{DimacsError, DimacsParser, DimacsWriter};
#[cfg(feature = "std")]
pub use parallel::{
    ParallelClauseSimplifier, ParallelProofChecker, PortfolioConfig as ParallelPortfolioConfig,
    PortfolioResult as ParallelPortfolioResult, PortfolioSolver as ParallelPortfolioSolver,
    ProofCheckConfig, ProofCheckResult, SimplificationConfig, SimplificationResult, SolverVariant,
};
#[cfg(feature = "std")]
pub use portfolio::{PortfolioConfig, PortfolioResult, PortfolioSolver, PortfolioStats};
#[cfg(feature = "profiling")]
pub use profiling::{
    ProfilingCategory, ProfilingCategorySnapshot, ProfilingSnapshot, ProfilingStats, ScopedTimer,
};
pub use proof::{
    ConclusionType, LratTranscript, LratTranscriptHandle, MemoryLratTracer, Proof, Tracer,
};
#[cfg(feature = "std")]
pub use proof::{DratTracer, DratWriter, LratTracer, LratWriter, ProofTrimmer};
#[cfg(feature = "std")]
pub use stats_dashboard::{StatsAggregator, StatsDashboard};
