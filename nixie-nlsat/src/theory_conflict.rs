// NLSAT status (0.3.0): pub(crate), not part of the public API. WIRED: the
// solver records every certified theory conflict into the tracker
// (`solver::inprocess::record_theory_conflict_vars`, called from
// `install_theory_conflict`) and boosts the involved variables' activity. Some
// analysis helpers (analyze_patterns / get_ranked_variables) remain unused,
// hence ``.
//! Theory conflict tracking for improved decision heuristics.
//!
//! This module tracks which variables and polynomials are involved in
//! theory conflicts (CAD reasoning failures) to improve variable ordering
//! and decision heuristics. Variables that frequently appear in conflicts
//! should be decided earlier.
//!
//! Key features:
//! - **Conflict Variable Tracking**: Track which variables appear in theory conflicts
//! - **Activity Boosting**: Boost VSIDS scores for conflict variables
//! - **Polynomial Conflict Analysis**: Identify problematic polynomial patterns
//! - **Decay Management**: Gradually decay conflict scores over time
//!
//! Reference: Z3's activity-based variable ordering with theory integration

use nixie_math::polynomial::{Polynomial, Var};
use rustc_hash::FxHashMap;
use std::collections::VecDeque;

/// Statistics for theory conflict tracking.
#[derive(Debug, Clone, Default)]
pub(crate) struct TheoryConflictStats {
    /// Total number of theory conflicts tracked.
    pub num_conflicts: u64,
    /// Number of variable activity boosts applied.
    pub num_boosts: u64,
    /// Number of conflict polynomials analyzed.
    pub num_polynomials_analyzed: u64,
}

/// Configuration for theory conflict tracking.
#[derive(Debug, Clone)]
pub(crate) struct TheoryConflictConfig {
    /// Activity boost factor for variables in conflicts.
    pub boost_factor: f64,
    /// Decay factor for conflict scores (0.0-1.0).
    pub decay_factor: f64,
    /// Maximum history size for recent conflicts.
    pub max_history: usize,
    /// Enable polynomial pattern analysis.
    pub enable_pattern_analysis: bool,
}

impl Default for TheoryConflictConfig {
    fn default() -> Self {
        Self {
            boost_factor: 2.0,
            decay_factor: 0.95,
            max_history: 100,
            enable_pattern_analysis: true,
        }
    }
}

/// Information about a single theory conflict.
#[derive(Debug, Clone)]
pub struct ConflictInfo {}

/// Theory conflict tracker.
pub(crate) struct TheoryConflictTracker {
    /// Configuration.
    config: TheoryConflictConfig,
    /// Variable conflict scores.
    var_scores: FxHashMap<Var, f64>,
    /// Recent conflict history.
    conflict_history: VecDeque<ConflictInfo>,
    /// Statistics.
    stats: TheoryConflictStats,
}

impl TheoryConflictTracker {
    /// Create a new theory conflict tracker.
    pub fn new() -> Self {
        Self::with_config(TheoryConflictConfig::default())
    }

    /// Create a new tracker with the given configuration.
    pub fn with_config(config: TheoryConflictConfig) -> Self {
        Self {
            config,
            var_scores: FxHashMap::default(),
            conflict_history: VecDeque::new(),
            stats: TheoryConflictStats::default(),
        }
    }

    /// Record a theory conflict involving the given variables and polynomials.
    pub fn record_conflict(&mut self, variables: Vec<Var>, polynomials: Vec<Polynomial>) {
        self.stats.num_conflicts += 1;
        self.stats.num_polynomials_analyzed += polynomials.len() as u64;

        // Calculate conflict score based on problem size
        let score = self.calculate_conflict_score(&variables, &polynomials);

        // Boost activity for all involved variables
        for &var in &variables {
            let current_score = self.var_scores.get(&var).copied().unwrap_or(0.0);
            let new_score = current_score + score * self.config.boost_factor;
            self.var_scores.insert(var, new_score);
            self.stats.num_boosts += 1;
        }

        // Add to history
        let info = ConflictInfo {};

        self.conflict_history.push_front(info);

        // Limit history size
        while self.conflict_history.len() > self.config.max_history {
            self.conflict_history.pop_back();
        }

        // Apply decay to old scores
        self.decay_scores();
    }

    /// Calculate the score for a conflict based on its characteristics.
    fn calculate_conflict_score(&self, variables: &[Var], polynomials: &[Polynomial]) -> f64 {
        let mut score = 1.0;

        // Small conflicts are more important (indicate tight constraints)
        if !variables.is_empty() {
            score += 10.0 / variables.len() as f64;
        }

        // High-degree polynomials indicate harder problems
        if self.config.enable_pattern_analysis {
            let max_degree = polynomials
                .iter()
                .map(|p| p.total_degree() as usize)
                .max()
                .unwrap_or(0);
            score += max_degree as f64 * 0.5;
        }

        score
    }

    /// Decay all variable conflict scores.
    fn decay_scores(&mut self) {
        for score in self.var_scores.values_mut() {
            *score *= self.config.decay_factor;
        }
    }

    /// Get statistics.
    #[cfg(test)]
    pub fn stats(&self) -> &TheoryConflictStats {
        &self.stats
    }
}

impl Default for TheoryConflictTracker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
