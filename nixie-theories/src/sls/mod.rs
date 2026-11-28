//! Stochastic Local Search (SLS) Theory Integration
//!
//! Provides SLS-based solving for hard satisfiability problems.
//! Implements WalkSAT, GSAT, and adaptive local search algorithms.
//!
//! # Overview
//!
//! SLS methods complement exact SAT/SMT solving by:
//! - Finding satisfying assignments for hard random instances
//! - Providing initial solutions for optimization
//! - Escaping local minima through randomized moves
//!
//! # Algorithms
//!
//! - WalkSAT: Random walk with focused moves
//! - GSAT: Greedy SAT with random restarts
//! - Adaptive: Dynamic parameter tuning
//!
//! # Example
//!
//! ```ignore
//! use nixie_theories::sls::{SlsSolver, SlsConfig, SlsAlgorithm};
//!
//! let mut solver = SlsSolver::new(SlsConfig::default());
//! solver.add_clause(&[1, -2, 3]);
//! solver.add_clause(&[-1, 2, 3]);
//! let result = solver.solve();
//! ```

mod portfolio;
mod repair;
mod restart;
mod scoring;
mod types;
mod walk;

// Re-export all public types from submodules
pub use portfolio::{
    HybridSlsInterface, PortfolioConfig, PortfolioSls, WeightedSlsConfig, WeightedSlsSolver,
    WeightedSlsStats, YalsatConfig, YalsatSolver,
};
pub use repair::{
    BackboneDetector, ClauseSimplifier, DiversificationManager, DiversificationStrategy, PhaseMode,
    PhaseSaver, SolutionLearner, SolutionVerifier, VerificationResult,
};
pub use restart::{RestartManager, RestartStrategy};
pub use scoring::{
    CcanrConfig, CcanrEnhancer, ClauseImportance, ClauseWeightManager, DdfwConfig, DdfwManager,
    VarActivity, VarSelectHeuristic, WeightingScheme,
};
pub use types::{ClauseId, Lit, SlsAlgorithm, SlsConfig, SlsResult, SlsSolver, SlsStats, Var};
pub use walk::{
    BmsConfig, BmsSelector, FocusedWalk, FocusedWalkConfig, NoveltyConfig, NoveltySelector,
    SparrowConfig, SparrowSelector,
};

#[cfg(test)]
mod tests;
