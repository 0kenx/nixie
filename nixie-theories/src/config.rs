//! Configuration options for theory solvers
//!
//! This module provides configurable parameters for controlling
//! resource limits, algorithmic choices, and optimization strategies
//! across all theory solvers.

/// Configuration for simplex-based arithmetic solvers
#[derive(Debug, Clone)]
pub struct SimplexConfig {
    /// Maximum number of pivot operations before timeout
    pub max_pivots: usize,
    /// Enable bound tightening optimizations
    pub enable_bound_tightening: bool,
    /// Enable coefficient normalization
    pub enable_normalization: bool,
    /// Feasibility driver: sum-of-infeasibilities (King/Barrett/Dutertre,
    /// FMCAD'13; cvc5 `soi_simplex.cpp`) instead of the default
    /// one-violation primal repair.  The SOI driver minimizes the global
    /// infeasibility sum with dual-like steps; when it cannot improve (or
    /// hits its budget/overflow) it falls back to the standard driver from
    /// the current basis, and ALL conflicts still come from the existing
    /// exact explanation path – no new certificate surface.  Default off
    /// (see agent/memory/studies/2026-08-soi-simplex.md).
    pub enable_soi: bool,
}

impl Default for SimplexConfig {
    fn default() -> Self {
        Self {
            max_pivots: 100_000,
            enable_bound_tightening: true,
            enable_normalization: true,
            enable_soi: false,
        }
    }
}

/// Configuration for linear integer arithmetic solver
#[derive(Debug, Clone)]
pub struct LiaConfig {
    /// Maximum branch-and-bound tree depth
    pub max_depth: usize,
    /// Maximum number of cutting planes to generate
    pub max_cuts: usize,
    /// Enable Gomory cuts
    pub enable_gomory_cuts: bool,
    /// Enable MIR (Mixed Integer Rounding) cuts
    pub enable_mir_cuts: bool,
    /// Enable CG (Chvátal-Gomory) cuts
    pub enable_cg_cuts: bool,
    /// Branching heuristic
    pub branching_heuristic: BranchingHeuristic,
    /// Strong branching: max simplex iterations per candidate evaluation
    pub strong_branching_iterations: usize,
    /// Strong branching: max number of candidates to evaluate (0 = all)
    pub strong_branching_candidates: usize,
}

impl Default for LiaConfig {
    fn default() -> Self {
        Self {
            max_depth: 1000,
            max_cuts: 100,
            enable_gomory_cuts: true,
            enable_mir_cuts: true,
            enable_cg_cuts: true,
            branching_heuristic: BranchingHeuristic::FirstFractional,
            strong_branching_iterations: 10,
            strong_branching_candidates: 5,
        }
    }
}

/// Branching heuristic for integer arithmetic
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchingHeuristic {
    /// Select first fractional variable found
    FirstFractional,
    /// Select most fractional variable (closest to 0.5)
    MostFractional,
    /// Select variable with highest pseudo-cost
    PseudoCost,
    /// Strong branching: evaluate both branch directions before committing
    /// Most expensive but often reduces tree size by 20-50%
    StrongBranching,
}

/// Configuration for bit-vector solver
#[derive(Debug, Clone)]
pub struct BvConfig {
    /// Enable word-level propagation before bit-blasting
    pub enable_word_level_propagation: bool,
    /// Enable lazy bit-blasting (only blast when needed)
    pub enable_lazy_blasting: bool,
    /// Bit-width threshold for switching strategies
    pub large_bitvector_threshold: u32,
    /// The theory's experiment switches (ADR 0028): the typed default; the
    /// orchestrator hands the configuration's table to the solver it builds.
    pub knobs: crate::knobs::Knobs,
    /// The seed of the SAT engine this solver embeds for a bit-blasted
    /// formula ([`nixie_sat::SatKnobs::rng_seed`], the `NIXIE_SAT_SEED`
    /// row): the orchestrator hands its configuration's value down, so a
    /// bit-vector cell searches the seed's trajectory on this engine as on
    /// the CDCL(T) core (issue #294).  Unset is the engine's default seed;
    /// the engine's other switches stay its own configuration's.
    pub sat_rng_seed: Option<u64>,
}

impl Default for BvConfig {
    fn default() -> Self {
        Self {
            enable_word_level_propagation: true,
            enable_lazy_blasting: true,
            large_bitvector_threshold: 64,
            knobs: crate::knobs::Knobs::default(),
            sat_rng_seed: None,
        }
    }
}

/// Configuration for theory combination
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct CombinationConfig {
    /// Maximum size of lemma cache (0 = unlimited)
    pub max_lemma_cache_size: usize,
}
#[cfg(test)]
impl Default for CombinationConfig {
    fn default() -> Self {
        Self {
            max_lemma_cache_size: 10_000,
        }
    }
}

/// Global configuration for all theory solvers
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct TheoryConfig {
    /// Simplex configuration
    pub simplex: SimplexConfig,
    /// Linear integer arithmetic configuration
    pub lia: LiaConfig,
    /// Theory combination configuration
    pub combination: CombinationConfig,
}

#[cfg(test)]
impl TheoryConfig {
    /// Create a configuration optimized for performance
    #[must_use]
    #[cfg(test)]
    pub fn fast() -> Self {
        Self {
            simplex: SimplexConfig {
                max_pivots: 50_000,
                enable_bound_tightening: true,
                enable_normalization: true,

                enable_soi: false,
            },
            lia: LiaConfig {
                max_depth: 5000,
                max_cuts: 500,
                enable_gomory_cuts: true,
                enable_mir_cuts: true,
                enable_cg_cuts: true,
                branching_heuristic: BranchingHeuristic::StrongBranching,
                strong_branching_iterations: 20,
                strong_branching_candidates: 10,
            },
            combination: CombinationConfig {
                max_lemma_cache_size: 50_000,
            },
        }
    }

    /// Create a configuration optimized for small problems
    #[must_use]
    #[cfg(test)]
    pub fn small() -> Self {
        Self {
            simplex: SimplexConfig {
                max_pivots: 1_000,
                enable_bound_tightening: false,
                enable_normalization: false,

                enable_soi: false,
            },
            lia: LiaConfig {
                max_depth: 100,
                max_cuts: 10,
                enable_gomory_cuts: false,
                enable_mir_cuts: false,
                enable_cg_cuts: false,
                branching_heuristic: BranchingHeuristic::FirstFractional,
                strong_branching_iterations: 5,
                strong_branching_candidates: 3,
            },
            combination: CombinationConfig {
                max_lemma_cache_size: 100,
            },
        }
    }
}

#[cfg(test)]
mod tests;
