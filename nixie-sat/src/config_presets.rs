//! Solver Configuration Presets
//!
//! Pre-configured solver profiles optimized for different problem classes.
//! These presets are based on extensive empirical testing and competition
//! results from modern SAT solvers.
//!
//! # Inprocessing is disabled in every preset (measured, not soundness)
//!
//! **Inprocessing defaults** (2026-09-07): the CaDiCaL preset runs
//! `enable_inprocessing: true` with the **effort-scheduled** round bundle
//! (cadical `SET_EFFORT_LIMIT` budgets, log-growing interval, budgeted
//! vivify – the `sched-vivon` arm of
//! `agent/memory/studies/2026-09-07-inproc-effort-schedule.md`: 0.83× conflicts
//! geomean corpus-wide at 5 seeds, P(solve) tied, 0 mismatches).
//! Other presets keep it off.  The soundness history below stands: an
//! earlier version of this note attributed the off-default to a soundness
//! defect inherited from upstream
//! (a "hanging unit at a propagation fixpoint" from missing watch rebuilds,
//! with `pigeonhole(7,6)` + `inprocessing_interval: 1` cited as a false
//! `Sat`).  **That repro no longer reproduces**: the intervening
//! clause-management soundness fixes (`retire_clause`'s reason fixups and
//! binary-edge purge, the DRAT-deletion completion, the subsumption
//! promotion rule, the deletion-aware arena reads) closed it.  Re-verified
//! 2026-08-25: `pigeonhole(4..9, 3..8)` × interval {1, 97, 5000} all answer
//! `Unsat` in debug *and* release, and 80 satcomp files under
//! `INPROCESS=1` show **0 verdict mismatches against a real `cadical`**
//! (see `agent/memory/studies/2026-08-inprocessing-soundness-recheck.md`;
//! the decision the measurement supports is ADR 0003).
//!
//! The presets stay off for the *performance* reason, most recently
//! re-measured on the 54-file standing corpus with deterministic
//! counters (2026-09-04, `agent/memory/studies/2026-09-04-inprocessing-standing-
//! corpus.md`): solved-at-cap 50 → 42 under the full bundle, with a
//! strongly bimodal per-file effect – the periodic mid-search inprocess
//! rounds win 2–6× conflicts-to-verdict on the clause-DB-heavy tail
//! (FmlaEquivChain reaches kissat parity) and simultaneously destroy
//! phase-guided model finding on 9 sat files.  The pre-search one-shot
//! beyond default ELS+BVE is a measured no-op (bit-identical
//! trajectories).  What is open is a *gating policy* for the mid-search
//! rounds, not an unconditional flip.

use crate::solver::{RestartStrategy, SolverConfig};

/// Preset categories for different problem types
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConfigPreset {
    /// Default balanced configuration
    Default,
    /// Optimized for industrial/structured problems
    Industrial,
    /// Optimized for random/uniform problems
    Random,
    /// Optimized for cryptographic problems
    Cryptographic,
    /// Optimized for hardware verification
    Hardware,
    /// Aggressive configuration for quick results
    Aggressive,
    /// Conservative configuration for hard problems
    Conservative,
    /// Glucose-style configuration
    Glucose,
    /// MiniSAT-style configuration
    MiniSat,
    /// CaDiCaL-style configuration
    CaDiCaL,
}

impl ConfigPreset {
    /// Get the solver configuration for this preset
    #[must_use]
    pub fn config(self) -> SolverConfig {
        match self {
            Self::Default => Self::default_config(),
            Self::Industrial => Self::industrial_config(),
            Self::Random => Self::random_config(),
            Self::Cryptographic => Self::cryptographic_config(),
            Self::Hardware => Self::hardware_config(),
            Self::Aggressive => Self::aggressive_config(),
            Self::Conservative => Self::conservative_config(),
            Self::Glucose => Self::glucose_config(),
            Self::MiniSat => Self::minisat_config(),
            Self::CaDiCaL => Self::cadical_config(),
        }
    }

    /// Canonical kebab-case name of this preset, as accepted on the CLI
    /// (`nixie --preset <name>`) and by the `PRESET=` env of `cnf_bench`.
    /// Single source of truth: `from_name` is its inverse.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Industrial => "industrial",
            Self::Random => "random",
            Self::Cryptographic => "cryptographic",
            Self::Hardware => "hardware",
            Self::Aggressive => "aggressive",
            Self::Conservative => "conservative",
            Self::Glucose => "glucose",
            Self::MiniSat => "minisat",
            Self::CaDiCaL => "cadical",
        }
    }

    /// Parse a preset name (ASCII case-insensitive).
    /// Returns `None` for unknown names – callers must surface that as an
    /// error, never silently fall through to a default configuration.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        let lowered = name.to_ascii_lowercase();
        Self::all_presets()
            .iter()
            .copied()
            .find(|p| p.name() == lowered)
    }

    /// Default balanced configuration
    fn default_config() -> SolverConfig {
        SolverConfig::default()
    }

    /// Industrial/structured problems configuration
    ///
    /// Characteristics:
    /// - Heavy use of clause minimization
    /// - Glucose-style restarts
    /// - Aggressive inprocessing
    /// - LRB branching heuristic
    fn industrial_config() -> SolverConfig {
        SolverConfig {
            clause_deletion_threshold: 15000,
            random_polarity_prob_stable: Some(0.0),
            use_lrb_branching: true, // LRB for structured problems
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Random/uniform problems configuration
    ///
    /// Characteristics:
    /// - VSIDS branching (classic)
    /// - Geometric restarts
    /// - Less aggressive preprocessing
    /// - Higher random polarity
    fn random_config() -> SolverConfig {
        SolverConfig {
            restart_interval: 50,
            restart_multiplier: 2.0,
            var_decay: 0.90,
            clause_decay: 0.95,
            random_polarity_prob: 0.10,
            restart_strategy: RestartStrategy::Geometric,
            inprocessing_interval: 10000,
            enable_chronological_backtrack: false,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Cryptographic problems configuration
    ///
    /// Characteristics:
    /// - XOR-aware techniques
    /// - Longer restart intervals
    /// - CHB branching
    /// - Heavy clause minimization
    fn cryptographic_config() -> SolverConfig {
        SolverConfig {
            restart_interval: 200,
            restart_multiplier: 1.3,
            clause_deletion_threshold: 20000,
            var_decay: 0.98,
            random_polarity_prob: 0.01,
            random_polarity_prob_stable: Some(0.0),
            restart_strategy: RestartStrategy::Luby,
            use_chb_branching: true, // CHB good for crypto
            inprocessing_interval: 10000,
            chrono_backtrack_threshold: 50,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Hardware verification configuration
    ///
    /// Characteristics:
    /// - Similar to industrial but more aggressive
    /// - Gate detection and exploitation
    /// - LRB branching
    /// - Frequent restarts
    fn hardware_config() -> SolverConfig {
        SolverConfig {
            restart_interval: 80,
            restart_multiplier: 1.4,
            clause_deletion_threshold: 12000,
            random_polarity_prob_stable: Some(0.0),
            use_lrb_branching: true,
            inprocessing_interval: 3000, // More frequent
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Aggressive configuration for quick results
    ///
    /// Characteristics:
    /// - Frequent restarts
    /// - Aggressive clause deletion
    /// - High random polarity
    /// - Less preprocessing
    fn aggressive_config() -> SolverConfig {
        SolverConfig {
            restart_interval: 30,
            restart_multiplier: 1.1,
            clause_deletion_threshold: 5000,
            var_decay: 0.85,
            clause_decay: 0.90,
            random_polarity_prob: 0.15,
            restart_strategy: RestartStrategy::Geometric,
            inprocessing_interval: 20000,
            enable_chronological_backtrack: false,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Conservative configuration for hard problems
    ///
    /// Characteristics:
    /// - Longer restart intervals
    /// - Keep more clauses
    /// - Lower random polarity
    /// - Extensive preprocessing
    fn conservative_config() -> SolverConfig {
        SolverConfig {
            restart_interval: 500,
            restart_multiplier: 2.0,
            clause_deletion_threshold: 50000,
            var_decay: 0.99,
            random_polarity_prob: 0.01,
            random_polarity_prob_stable: Some(0.0),
            restart_strategy: RestartStrategy::Luby,
            use_lrb_branching: true,
            inprocessing_interval: 2000,
            chrono_backtrack_threshold: 200,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Glucose-style configuration
    ///
    /// Based on Glucose SAT solver parameters
    fn glucose_config() -> SolverConfig {
        SolverConfig {
            random_polarity_prob_stable: Some(0.0),
            inprocessing_interval: 10000,
            enable_chronological_backtrack: false,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// MiniSAT-style configuration
    ///
    /// Based on classic MiniSAT parameters
    fn minisat_config() -> SolverConfig {
        SolverConfig {
            clause_deletion_threshold: 8000,
            random_polarity_prob: 0.0,
            random_polarity_prob_stable: Some(0.0),
            restart_strategy: RestartStrategy::Luby,
            inprocessing_interval: 10000,
            enable_chronological_backtrack: false,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// CaDiCaL-style configuration
    ///
    /// Based on CaDiCaL SAT solver parameters
    fn cadical_config() -> SolverConfig {
        SolverConfig {
            // Pre-search factoring on (2026-09-18 powered landing: 10 seeds
            // x the 30-instance corpus, conflicts geomean 0.632, solved 268
            // = 268, 0 verdict mismatches; oddball 0.008x / Break_t 0.067x
            // / x9 0.658x, worst cell Break_12_30 1.392 with every cell
            // solved; the mid-search rounds stay off - they measured 60x
            // wall at zero introductions on b21/b22, see
            // `factor_mid_rounds_enabled` and
            // agent/memory/studies/2026-09-18-factor-presearch.md).
            enable_factoring: true,
            restart_multiplier: 1.4,
            clause_deletion_threshold: 12000,
            random_polarity_prob: 0.01,
            random_polarity_prob_stable: Some(0.0),
            enable_inprocessing: true, // DEFAULT-ON since 2026-09-07 (user-directed
            // landing of the effort-scheduled bundle; see the revision
            // history below).  History: the flat-interval absolute-budget
            // bundle measured net-negative (2026-09-04: 50->42 solved,
            // rounds burned the cap).  The effort schedule (cadical
            // SET_EFFORT_LIMIT budgets + log-growing interval + budgeted
            // vivify, `sched-vivon` arm) reversed that: 0.83x conflicts
            // geomean corpus-wide at 5 seeds (sat 0.837 / unsat 0.813),
            // P(solve) statistically tied (191 vs 194, sign p=0.71),
            // 0 verdict mismatches over 810 paired cells + 68k fuzz +
            // z3-parity clean (agent/memory/studies/
            // 2026-09-07-inproc-effort-schedule.md).  Opt-out knobs:
            // NIXIE_INPROC_SCHED=0 (legacy flat schedule),
            // NIXIE_INPROC_VIVSKIP=1 (cadical vivifythresh skip).  The ELS
            // round itself stays off (`enable_equiv_substitution`, the
            // default): the 2026-09-05 study measured it net-negative at
            // the cap independent of the schedule work.
            enable_bve: true, // cadical parity: elimination is a default inprocessing
            // technique in CaDiCaL.  Sound since the 2026-08-17 port's
            // six-bug sweep; landed as a default in 0ed8543 after the
            // eliminator single-pass queue / ELS rewrite / probe schedule
            // work.  (An SBVA-commit regex accidentally reset this to
            // false, silently reverting the default flip and regressing
            // the elimination-dependent families – caught by the pete
            // cxs-bp differential canary flipping unsat->sat; see the
            // SBVA study erratum.)
            inprocessing_interval: 4000,
            enable_failed_literal_probing: true,
            enable_hyper_binary_probing: true,
            ..SolverConfig::default()
        }
    }

    /// Get a description of this preset
    #[must_use]
    pub const fn description(self) -> &'static str {
        match self {
            Self::Default => "Balanced configuration suitable for most problems",
            Self::Industrial => "Optimized for industrial/structured SAT instances",
            Self::Random => "Optimized for random/uniform SAT instances",
            Self::Cryptographic => "Optimized for cryptographic and XOR-heavy problems",
            Self::Hardware => "Optimized for hardware verification problems",
            Self::Aggressive => "Aggressive settings for quick results",
            Self::Conservative => "Conservative settings for hard/challenging problems",
            Self::Glucose => "Glucose SAT solver style configuration",
            Self::MiniSat => "Classic MiniSAT style configuration",
            Self::CaDiCaL => "CaDiCaL SAT solver style configuration",
        }
    }

    /// List all available presets
    #[must_use]
    pub fn all_presets() -> &'static [ConfigPreset] {
        &[
            Self::Default,
            Self::Industrial,
            Self::Random,
            Self::Cryptographic,
            Self::Hardware,
            Self::Aggressive,
            Self::Conservative,
            Self::Glucose,
            Self::MiniSat,
            Self::CaDiCaL,
        ]
    }
}

impl core::fmt::Display for ConfigPreset {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self {
            Self::Default => "Default",
            Self::Industrial => "Industrial",
            Self::Random => "Random",
            Self::Cryptographic => "Cryptographic",
            Self::Hardware => "Hardware",
            Self::Aggressive => "Aggressive",
            Self::Conservative => "Conservative",
            Self::Glucose => "Glucose",
            Self::MiniSat => "MiniSAT",
            Self::CaDiCaL => "CaDiCaL",
        };
        write!(f, "{}", name)
    }
}

#[cfg(test)]
mod tests;
