//! # nixie-opt
//!
//! MaxSAT: weighted and partial MaxSAT over CNF, with the core-guided,
//! hitting-set, cardinality-encoding and local-search algorithms the field
//! runs on. The shipped path is `nixie --maxsat FILE.wcnf` (`nixie-cli`),
//! which reads a WCNF instance and hands it to `MaxSatSolver`.
//!
//! This crate is the MaxSAT stack and only that (issue #66): optimization
//! over SMT formulas – the SMT-LIB `minimize`/`maximize` commands, the
//! HTTP server's `/optimize`, the wasm `optimize` API – is
//! `nixie_solver::optimization::Optimizer`, executed by the solver that
//! owns the script. Until issue #66 this crate carried a second set of
//! SMT-side drivers (`omt`, `context`, `maxsmt`, `objective`, `pareto`,
//! `smtlib`) that reached the same solver through a different door and were
//! reached by no binary; they are deleted, so a reader who wants OMT has one
//! place to look and a reader who wants MaxSAT has this crate.
//!
//! ## Features
//!
//! - **MaxSAT**: Core-guided algorithms (Fu-Malik, OLL, MSU3, WMax, RC2)
//! - **Advanced**: MaxHS, IHS, SortMax, PMRES, totalizer and cardinality
//!   networks
//! - **Hybrid & portfolio**: SLS with exact solvers, LNS, algorithm selection
//! - **WCNF**: the input format, read by the CLI
//!
//! ## Examples
//!
//! ### Basic MaxSAT Usage
//!
//! ```rust,ignore
//! use nixie_opt::{MaxSatSolver, Weight};
//! use nixie_sat::{Lit, Var};
//!
//! let mut solver = MaxSatSolver::new();
//!
//! // Add hard constraint: x0 must be true
//! solver.add_hard([Lit::pos(Var::new(0))]);
//!
//! // Add soft constraints with weights
//! solver.add_soft_weighted([Lit::neg(Var::new(0))], Weight::from(5));
//! solver.add_soft([Lit::pos(Var::new(1))]);
//!
//! // Solve and get optimal solution
//! match solver.solve() {
//!     Ok(result) => {
//!         tracing::info!("Result: {}", result);
//!         tracing::info!("Cost: {}", solver.cost());
//!     }
//!     Err(e) => tracing::info!("Error: {}", e),
//! }
//! ```
//!
//! ### Algorithm Selection
//!
//! ```rust,ignore
//! use nixie_opt::{MaxSatSolver, MaxSatConfig, MaxSatAlgorithm};
//!
//! // Use OLL algorithm for instances with many cores
//! let config = MaxSatConfig::builder()
//!     .algorithm(MaxSatAlgorithm::Oll)
//!     .max_iterations(10000)
//!     .build();
//!
//! let mut solver = MaxSatSolver::with_config(config);
//! // ... add constraints and solve
//! ```
//!
//! ### Weighted MaxSAT
//!
//! ```rust,ignore
//! use nixie_opt::{MaxSatSolver, MaxSatAlgorithm, MaxSatConfig, Weight};
//!
//! let config = MaxSatConfig::builder()
//!     .algorithm(MaxSatAlgorithm::WMax)
//!     .build();
//!
//! let mut solver = MaxSatSolver::with_config(config);
//!
//! // Add soft constraints with different weights
//! solver.add_soft_weighted(clause1, Weight::from(10));
//! solver.add_soft_weighted(clause2, Weight::from(5));
//! solver.add_soft_weighted(clause3, Weight::from(2));
//! ```
//!
//! For complete working examples, see the `examples/` directory:
//! - `scheduling.rs` - Task scheduling with preferences
//! - `resource_allocation.rs` - Resource allocation optimization
//! - `algorithm_comparison.rs` - Comparing different algorithms
//!
//! ## Reference
//!
//! Z3's `opt/` directory, particularly:
//! - `opt_context.cpp` - Main optimization context
//! - `maxsmt.cpp` - MaxSMT solver
//! - `maxcore.cpp` - Core-guided MaxSAT
//! - `optsmt.cpp` - Objective optimization
//! - `opt_pareto.cpp` - Pareto optimization

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]

// Native builds must never silently end up on nixie-time's frozen stub clock
// (the `nixie-time/std` feature in this crate's manifest is what selects the
// real one; see nixie-time/src/lib.rs). `wasm32-unknown-unknown` is excluded
// because it has no clock: there the frozen stub is the intended build.
#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
const _: () = assert!(!nixie_time::IS_FROZEN, "nixie-time/std must be forwarded");

pub mod cardinality_network;
pub mod hybrid;
pub mod ihs;
pub mod lns;
pub mod maxhs;
pub mod maxsat;
pub mod pmres;
pub mod pmres_enhanced;
pub mod portfolio;
pub mod preprocess;
pub mod rc2;
pub mod rc2_enhanced;
pub mod sls;
pub mod sortmax;
pub mod totalizer;
pub mod wcnf;

// Re-exports for convenience
pub use cardinality_network::{
    CardinalityClause, CardinalityNetworkEncoding, SortingNetwork,
    encode_at_most_k_cardinality_network,
};
pub use hybrid::{HybridConfig, HybridError, HybridSolver, HybridStats, HybridStrategy};
pub use ihs::{IhsConfig, IhsError, IhsSolver, IhsStats};
pub use lns::{
    Assignment, LnsConfig, LnsError, LnsResult, LnsSolver, LnsStats, NeighborhoodOp,
    NeighborhoodOperator, RestartManager, RestartStrategy,
};
pub use maxhs::{MaxHsConfig, MaxHsError, MaxHsSolver, MaxHsStats};
pub use maxsat::{
    Core, MaxSatAlgorithm, MaxSatConfig, MaxSatConfigBuilder, MaxSatError, MaxSatResult,
    MaxSatSolver, MaxSatStats, SoftClause, SoftId, Weight,
};
pub use pmres::{PmresConfig, PmresSolver, PmresStats};
pub use pmres_enhanced::{
    PmresConfig as PmresEnhancedConfig, PmresSolver as PmresEnhancedSolver,
    PmresStats as PmresEnhancedStats,
};
pub use portfolio::{
    PortfolioConfig, PortfolioError, PortfolioSolver, PortfolioStats, PortfolioStrategy,
    ProblemFeatures,
};
pub use preprocess::{PreprocessConfig, PreprocessStats, Preprocessor};
pub use rc2::{Rc2Config, Rc2Error, Rc2Solver, Rc2Stats};
pub use rc2_enhanced::{
    EnhancedRc2Config, EnhancedRc2Solver, EnhancedRc2Stats, StratificationStrategy,
};
pub use sls::{SlsConfig, SlsError, SlsSolver, SlsStats};
pub use sortmax::SortMaxSolver;
pub use totalizer::{
    CardinalityEncoding, IncrementalTotalizer, Totalizer, TotalizerClause, encode_at_most_k,
    encode_at_most_one_pairwise,
};
pub use wcnf::{WcnfError, WcnfInstance};
