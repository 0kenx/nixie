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
//!   pure-Rust LRAT checker (`nixie-proof`'s `lrat_check`). See the `proof` module for the
//!   tracer/dispatcher architecture (faithful port of cadical's
//!   `Proof`/`Tracer`).
//! - Local search integration
//! - AllSAT enumeration
//!
//! # Threading and cancellation model
//!
//! The search core is deliberately **single-threaded**, matching CaDiCaL
//! (see `cadical.cpp`: the parallelism that exists – the CLI's portfolio,
//! the cube solver – drives *independent* `Solver` instances share-nothing
//! and is layered on top of this contract, not inside it).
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
//! * **A running search can be watched.** [`Solver::set_poll`] attaches a
//!   hook the CDCL loop calls with its counters and decision level, at most
//!   once per 256 polls. A hook that returns `true` ends the search the way a
//!   raised interrupt flag does, and one that waits holds the search still –
//!   which is how a progress display and a pause are built without a second
//!   thread inside the solver.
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

mod prelude;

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
mod clause_size_manager;
#[cfg(feature = "clause-traffic")]
mod clause_traffic;
mod community;
mod community_partition;
mod config_presets;
mod cube;
pub(crate) mod diagnostics;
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
#[cfg(any(debug_assertions, test))]
mod invariants;
/// The embedded sub-solver behind SAT sweeping (kissat `kitten.c`
/// port; see `solver/sweep.rs`). Compiled unconditionally: the sweeper
/// is default-off at runtime (`NIXIE_SWEEP`), not at compile time, so
/// the arm is a pure runtime toggle.
mod kitten;
mod knobs;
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
/// Test-only overrides of a solver's knobs at its construction.
#[cfg(test)]
#[path = "solver/test_knobs.rs"]
pub(crate) mod test_knobs;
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
mod clause_exchange;
#[cfg(feature = "std")]
mod cube_solver;
#[cfg(feature = "std")]
pub mod dimacs;
#[cfg(feature = "profiling")]
pub mod profiling;
mod proof;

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
/// Diagnostics (`NIXIE_REASON_STATS`): BCP propagation counts split by whether
/// the reason clause was learned or original. Process-global atomics so the
/// stats harness can read them after `solve()`; diagnostic-only.
#[doc(hidden)]
pub static DIAG_REASON_LEARNED: core::sync::atomic::AtomicU64 =
    core::sync::atomic::AtomicU64::new(0);
#[doc(hidden)]
pub static DIAG_REASON_ORIGINAL: core::sync::atomic::AtomicU64 =
    core::sync::atomic::AtomicU64::new(0);
/// Diagnostics (`NIXIE_VMTF_SCAN` arms the counter): total linked-list steps
/// walked by `VMTF::next_decision` picks. Divide by decision count for the
/// mean scan length per decision – a growing value indicates search-pointer
/// stagnation.
#[doc(hidden)]
pub static DIAG_VMTF_SCAN: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Diagnostics (`NIXIE_BCP_STATS` arms all of these): per-event BCP
/// anatomy counters used by the throughput studies.
#[doc(hidden)]
pub mod diag_bcp {
    #[cfg(not(feature = "std"))]
    use core::sync::atomic::{AtomicU64, Ordering};
    #[cfg(feature = "std")]
    use std::sync::atomic::{AtomicU64, Ordering};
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
    /// Whether the counters are armed (`NIXIE_BCP_STATS`).
    pub fn enabled() -> bool {
        crate::diagnostics::diag().bcp_stats
    }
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
pub use knobs::{FreshSchedule, SatKnobs, SubsumeSchedule};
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
    BoxedBranchingHeuristic, BranchingHeuristic, RestartStrategy, SatEnvOverrides, SearchPoll,
    SearchProgress, Solver, SolverConfig, SolverError, SolverResult, SolverStats, TheoryCallback,
    TheoryCheckResult, boxed_heuristic,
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
pub use clause_exchange::{ClauseExchangeBuffer, ExchangeConfig, ExchangeStats, SharedClause};
#[cfg(feature = "std")]
pub use cube_solver::{
    CubeAndConquer, CubeSolveResult, CubeSolverConfig, CubeSolverStats, ParallelCubeSolver,
};
#[cfg(feature = "std")]
pub use dimacs::{DimacsError, DimacsParser, DimacsWriter};
#[cfg(feature = "profiling")]
pub use profiling::{
    ProfilingCategory, ProfilingCategorySnapshot, ProfilingSnapshot, ProfilingStats, ScopedTimer,
};
pub use proof::{
    ConclusionType, LratTranscript, LratTranscriptHandle, MemoryLratTracer, Proof, Tracer,
};
#[cfg(feature = "std")]
pub use proof::{DratTracer, DratWriter, LratTracer, LratWriter, ProofTrimmer};
