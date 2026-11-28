//! Large Neighborhood Search (LNS) for optimization.
//!
//! LNS is a metaheuristic optimization technique that works by:
//! 1. Starting with an initial solution
//! 2. Iteratively destroying part of the solution (using destroy operators)
//! 3. Repairing the destroyed part (using repair operators)
//! 4. Accepting the new solution based on criteria
//! 5. Using restart strategies to escape local optima
//!
//! Reference: Z3's optimization strategies and local search techniques

use crate::maxsat::Weight;
use rand::RngExt;
use std::collections::{HashMap, HashSet};
use thiserror::Error;

/// Errors that can occur during LNS
#[derive(Error, Debug)]
pub enum LnsError {
    /// No solution found
    #[error("no solution found")]
    NoSolution,
    /// Iteration limit exceeded
    #[error("iteration limit exceeded")]
    IterationLimit,
    /// Internal error
    #[error("internal error: {0}")]
    Internal(String),
}

/// Result of LNS optimization
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LnsResult {
    /// Found optimal or near-optimal solution
    Optimal,
    /// Found feasible solution but not proven optimal
    Feasible,
    /// No solution exists
    Unsatisfiable,
    /// Could not determine
    Unknown,
}

/// Configuration for LNS
#[derive(Debug, Clone)]
pub struct LnsConfig {
    /// Maximum number of iterations
    pub max_iterations: u32,
    /// Maximum time in seconds (0 = unlimited)
    pub max_time_sec: u32,
    /// Neighborhood destruction ratio (0.0 to 1.0)
    pub destroy_ratio: f64,
    /// Enable adaptive destruction ratio
    pub adaptive_destroy: bool,
    /// Restart threshold (restart after N non-improving iterations)
    pub restart_threshold: u32,
    /// Maximum number of restarts
    pub max_restarts: u32,
    /// Random seed
    pub random_seed: u64,
}

impl Default for LnsConfig {
    fn default() -> Self {
        Self {
            max_iterations: 10000,
            max_time_sec: 300,  // 5 minutes
            destroy_ratio: 0.3, // Destroy 30% of solution
            adaptive_destroy: true,
            restart_threshold: 100,
            max_restarts: 5,
            random_seed: 42,
        }
    }
}

/// Statistics from LNS
#[derive(Debug, Clone, Default)]
pub struct LnsStats {
    /// Number of iterations performed
    pub iterations: u32,
    /// Number of improvements found
    pub improvements: u32,
    /// Number of restarts performed
    pub restarts: u32,
    /// Number of destroy operations
    pub destroy_ops: u32,
    /// Number of repair operations
    pub repair_ops: u32,
    /// Best cost found
    pub best_cost: Option<Weight>,
}

/// A partial assignment of variables
#[derive(Debug, Clone)]
pub struct Assignment {
    /// Variable assignments (variable_id -> value)
    pub values: HashMap<u32, bool>,
}

impl Assignment {
    /// Create a new empty assignment
    pub fn new() -> Self {
        Self {
            values: HashMap::new(),
        }
    }

    /// Create from a map
    pub fn from_map(values: HashMap<u32, bool>) -> Self {
        Self { values }
    }

    /// Assign a variable
    pub fn assign(&mut self, var: u32, value: bool) {
        self.values.insert(var, value);
    }

    /// Get assignment for a variable
    pub fn get(&self, var: u32) -> Option<bool> {
        self.values.get(&var).copied()
    }

    /// Remove assignment for a variable
    pub fn unassign(&mut self, var: u32) {
        self.values.remove(&var);
    }

    /// Get all assigned variables
    pub fn assigned_vars(&self) -> HashSet<u32> {
        self.values.keys().copied().collect()
    }

    /// Get number of assigned variables
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Check if empty
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Clear all assignments
    pub fn clear(&mut self) {
        self.values.clear();
    }
}

impl Default for Assignment {
    fn default() -> Self {
        Self::new()
    }
}

/// Neighborhood operator type
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NeighborhoodOp {
    /// Random destruction
    Random,
    /// Destroy variables involved in violated constraints, ranked by the
    /// weights supplied via [`NeighborhoodOperator::set_violation_weights`].
    /// Falls back to uniform random destruction (explicitly, see
    /// `NeighborhoodOperator::destroy_violation_based`) if no weights
    /// have been supplied.
    ViolationBased,
    /// Destroy variables with high impact on the objective, ranked by the
    /// weights supplied via [`NeighborhoodOperator::set_objective_weights`].
    /// Falls back to uniform random destruction (explicitly, see
    /// `NeighborhoodOperator::destroy_objective_based`) if no weights
    /// have been supplied.
    ObjectiveBased,
    /// Destroy a contiguous block of variables
    BlockBased,
    /// Adaptive (choose based on recent performance)
    Adaptive,
}

/// Per-variable destruction-priority weight, keyed by variable id.
///
/// Used by [`NeighborhoodOp::ViolationBased`] (e.g. "number of currently
/// violated soft constraints this variable appears in") and
/// [`NeighborhoodOp::ObjectiveBased`] (e.g. "magnitude of this variable's
/// objective coefficient"). A variable absent from the map is treated as
/// weight `0.0`, i.e. the lowest destruction priority. This module has no
/// constraint or objective representation of its own -- it is the caller's
/// responsibility to derive these weights from the actual problem (see
/// [`NeighborhoodOperator::set_violation_weights`] /
/// [`NeighborhoodOperator::set_objective_weights`]).
pub type VariableWeights = HashMap<u32, f64>;

/// Restart strategy
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RestartStrategy {
    /// Never restart
    Never,
    /// Restart after N non-improving iterations
    Static,
    /// Geometric restart (Luby sequence)
    Luby,
    /// Adaptive restart based on performance
    Adaptive,
}

/// Neighborhood operator
pub struct NeighborhoodOperator {
    /// Operator type
    op_type: NeighborhoodOp,
    /// Random number generator
    rng: rand::rngs::StdRng,
    /// Per-variable weights for [`NeighborhoodOp::ViolationBased`]; see
    /// [`Self::set_violation_weights`].
    violation_weights: VariableWeights,
    /// Per-variable weights for [`NeighborhoodOp::ObjectiveBased`]; see
    /// [`Self::set_objective_weights`].
    objective_weights: VariableWeights,
}

impl NeighborhoodOperator {
    /// Create a new neighborhood operator
    pub fn new(op_type: NeighborhoodOp, seed: u64) -> Self {
        use rand::SeedableRng;
        Self {
            op_type,
            rng: rand::rngs::StdRng::seed_from_u64(seed),
            violation_weights: VariableWeights::default(),
            objective_weights: VariableWeights::default(),
        }
    }

    /// Supply per-variable violation weights driving
    /// [`NeighborhoodOp::ViolationBased`] destruction (see
    /// [`VariableWeights`]'s doc). Typically recomputed by the caller each
    /// iteration from the current assignment's actually-violated soft
    /// constraints. Passing an empty map makes violation-based destruction
    /// fall back to uniform random selection.
    pub fn set_violation_weights(&mut self, weights: VariableWeights) {
        self.violation_weights = weights;
    }

    /// Supply per-variable objective-impact weights driving
    /// [`NeighborhoodOp::ObjectiveBased`] destruction (see
    /// [`VariableWeights`]'s doc). Passing an empty map makes
    /// objective-based destruction fall back to uniform random selection.
    pub fn set_objective_weights(&mut self, weights: VariableWeights) {
        self.objective_weights = weights;
    }

    /// Destroy part of an assignment
    ///
    /// Returns the set of variables that were unassigned
    pub fn destroy(&mut self, assignment: &mut Assignment, ratio: f64) -> HashSet<u32> {
        match self.op_type {
            NeighborhoodOp::Random => self.destroy_random(assignment, ratio),
            NeighborhoodOp::ViolationBased => self.destroy_violation_based(assignment, ratio),
            NeighborhoodOp::ObjectiveBased => self.destroy_objective_based(assignment, ratio),
            NeighborhoodOp::BlockBased => self.destroy_block_based(assignment, ratio),
            NeighborhoodOp::Adaptive => self.destroy_random(assignment, ratio), // Default to random
        }
    }

    /// Random destruction
    fn destroy_random(&mut self, assignment: &mut Assignment, ratio: f64) -> HashSet<u32> {
        let count = (assignment.len() as f64 * ratio).ceil() as usize;
        let mut destroyed = HashSet::new();

        let vars: Vec<u32> = assignment.assigned_vars().into_iter().collect();
        let mut indices: Vec<usize> = (0..vars.len()).collect();

        // Shuffle and select first `count` variables
        use rand::prelude::SliceRandom;
        indices.shuffle(&mut self.rng);

        for &idx in indices.iter().take(count) {
            let var = vars[idx];
            assignment.unassign(var);
            destroyed.insert(var);
        }

        destroyed
    }

    /// Violation-based destruction: preferentially unassigns the variables
    /// that appear in the most currently-violated constraints, ranked by
    /// the weights supplied via [`Self::set_violation_weights`].
    ///
    /// Falls back to uniform random destruction only when no violation
    /// weights have been supplied at all (`self.violation_weights` is
    /// empty) -- an explicit, documented degradation for callers that
    /// haven't wired up constraint tracking, rather than the previous
    /// unconditional "always random" stub that made this variant behave
    /// identically to [`NeighborhoodOp::Random`] no matter what data was
    /// available.
    fn destroy_violation_based(&mut self, assignment: &mut Assignment, ratio: f64) -> HashSet<u32> {
        if self.violation_weights.is_empty() {
            return self.destroy_random(assignment, ratio);
        }
        Self::destroy_weighted(&mut self.rng, assignment, ratio, &self.violation_weights)
    }

    /// Objective-based destruction: preferentially unassigns the
    /// highest-objective-impact variables, ranked by the weights supplied
    /// via [`Self::set_objective_weights`].
    ///
    /// Same explicit random fallback as [`Self::destroy_violation_based`]
    /// when no weights have been supplied.
    fn destroy_objective_based(&mut self, assignment: &mut Assignment, ratio: f64) -> HashSet<u32> {
        if self.objective_weights.is_empty() {
            return self.destroy_random(assignment, ratio);
        }
        Self::destroy_weighted(&mut self.rng, assignment, ratio, &self.objective_weights)
    }

    /// Shared weighted-destruction routine used by both
    /// [`Self::destroy_violation_based`] and
    /// [`Self::destroy_objective_based`]: shuffles the assigned variables
    /// first (so ties -- including the many variables absent from
    /// `weights`, which are all weight `0.0` -- are broken in random
    /// order), then stable-sorts by descending weight, then unassigns the
    /// top `ratio` fraction.
    fn destroy_weighted(
        rng: &mut rand::rngs::StdRng,
        assignment: &mut Assignment,
        ratio: f64,
        weights: &VariableWeights,
    ) -> HashSet<u32> {
        let count = (assignment.len() as f64 * ratio).ceil() as usize;
        let mut destroyed = HashSet::new();

        let mut vars: Vec<u32> = assignment.assigned_vars().into_iter().collect();
        use rand::prelude::SliceRandom;
        vars.shuffle(rng);
        vars.sort_by(|a, b| {
            let wa = weights.get(a).copied().unwrap_or(0.0);
            let wb = weights.get(b).copied().unwrap_or(0.0);
            wb.partial_cmp(&wa).unwrap_or(std::cmp::Ordering::Equal)
        });

        for &var in vars.iter().take(count) {
            assignment.unassign(var);
            destroyed.insert(var);
        }

        destroyed
    }

    /// Block-based destruction (destroy contiguous block)
    fn destroy_block_based(&mut self, assignment: &mut Assignment, ratio: f64) -> HashSet<u32> {
        let count = (assignment.len() as f64 * ratio).ceil() as usize;
        let mut destroyed = HashSet::new();

        let vars: Vec<u32> = assignment.assigned_vars().into_iter().collect();
        if vars.is_empty() {
            return destroyed;
        }

        // Select a random starting position
        let start = self.rng.random_range(0..vars.len());

        // Destroy a contiguous block (wrapping around)
        for i in 0..count.min(vars.len()) {
            let idx = (start + i) % vars.len();
            let var = vars[idx];
            assignment.unassign(var);
            destroyed.insert(var);
        }

        destroyed
    }
}

/// Restart manager
pub struct RestartManager {
    /// Strategy
    strategy: RestartStrategy,
    /// Threshold for static restart
    threshold: u32,
    /// Current non-improving iterations
    non_improving: u32,
    /// Restart count
    restart_count: u32,
    /// Luby sequence index
    luby_index: u32,
}

impl RestartManager {
    /// Create a new restart manager
    pub fn new(strategy: RestartStrategy, threshold: u32) -> Self {
        Self {
            strategy,
            threshold,
            non_improving: 0,
            restart_count: 0,
            luby_index: 0,
        }
    }

    /// Record an iteration (with or without improvement)
    pub fn record_iteration(&mut self, improved: bool) {
        if improved {
            self.non_improving = 0;
        } else {
            self.non_improving += 1;
        }
    }

    /// Check if restart should occur
    pub fn should_restart(&mut self) -> bool {
        match self.strategy {
            RestartStrategy::Never => false,
            RestartStrategy::Static => {
                if self.non_improving >= self.threshold {
                    self.non_improving = 0;
                    self.restart_count += 1;
                    true
                } else {
                    false
                }
            }
            RestartStrategy::Luby => {
                let luby_value = self.luby_sequence(self.luby_index);
                if self.non_improving >= luby_value * self.threshold {
                    self.non_improving = 0;
                    self.restart_count += 1;
                    self.luby_index += 1;
                    true
                } else {
                    false
                }
            }
            RestartStrategy::Adaptive => {
                // Simple adaptive: exponential backoff
                let threshold = self.threshold * (1 << self.restart_count.min(10));
                if self.non_improving >= threshold {
                    self.non_improving = 0;
                    self.restart_count += 1;
                    true
                } else {
                    false
                }
            }
        }
    }

    /// Get restart count
    pub fn restart_count(&self) -> u32 {
        self.restart_count
    }

    /// Reset restart manager
    pub fn reset(&mut self) {
        self.non_improving = 0;
        self.restart_count = 0;
        self.luby_index = 0;
    }

    /// Compute Luby sequence value
    ///
    /// The Luby sequence is: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
    fn luby_sequence(&self, index: u32) -> u32 {
        // Standard Luby sequence implementation
        // L(1) = 1, L(n) = 2^(k-1) if n = 2^k - 1, else L(n - 2^(k-1) + 1)
        let mut i = index;
        let mut size = 1u32;

        // Find the size of the sequence block containing index i
        while size < i + 1 {
            size = 2 * size + 1;
        }

        // Navigate down to find the actual value
        while size - 1 != i {
            size = (size - 1) >> 1;
            if i >= size {
                i -= size;
            }
        }

        (size + 1) >> 1
    }
}

/// LNS solver
pub struct LnsSolver {
    /// Configuration
    config: LnsConfig,
    /// Statistics
    stats: LnsStats,
    /// Current best assignment
    best_assignment: Option<Assignment>,
    /// Neighborhood operator
    operator: NeighborhoodOperator,
    /// Restart manager
    restart_manager: RestartManager,
}

impl LnsSolver {
    /// Create a new LNS solver
    pub fn new() -> Self {
        Self::with_config(LnsConfig::default())
    }

    /// Create a new LNS solver with configuration
    pub fn with_config(config: LnsConfig) -> Self {
        let operator = NeighborhoodOperator::new(NeighborhoodOp::Random, config.random_seed);
        let restart_manager =
            RestartManager::new(RestartStrategy::Static, config.restart_threshold);

        Self {
            config,
            stats: LnsStats::default(),
            best_assignment: None,
            operator,
            restart_manager,
        }
    }

    /// Set neighborhood operator type
    pub fn set_operator(&mut self, op_type: NeighborhoodOp) {
        self.operator = NeighborhoodOperator::new(op_type, self.config.random_seed);
    }

    /// Set restart strategy
    pub fn set_restart_strategy(&mut self, strategy: RestartStrategy) {
        self.restart_manager = RestartManager::new(strategy, self.config.restart_threshold);
    }

    /// Supply per-variable violation weights driving
    /// [`NeighborhoodOp::ViolationBased`] destruction. Callers should
    /// recompute these from the actually-violated soft constraints of the
    /// current [`Self::best_assignment`] before each [`Self::iterate`] call
    /// that uses that operator; see [`NeighborhoodOperator::set_violation_weights`].
    pub fn set_violation_weights(&mut self, weights: VariableWeights) {
        self.operator.set_violation_weights(weights);
    }

    /// Supply per-variable objective-impact weights driving
    /// [`NeighborhoodOp::ObjectiveBased`] destruction; see
    /// [`NeighborhoodOperator::set_objective_weights`].
    pub fn set_objective_weights(&mut self, weights: VariableWeights) {
        self.operator.set_objective_weights(weights);
    }

    /// Initialize with an assignment
    pub fn initialize(&mut self, initial: Assignment) {
        self.best_assignment = Some(initial);
        self.stats = LnsStats::default();
    }

    /// Perform one LNS iteration
    ///
    /// Returns true if an improvement was found
    pub fn iterate(&mut self) -> Result<bool, LnsError> {
        // Get current assignment
        let Some(mut current) = self.best_assignment.clone() else {
            return Err(LnsError::NoSolution);
        };

        self.stats.iterations += 1;

        // Destroy part of the solution
        let destroy_ratio = if self.config.adaptive_destroy {
            // Adaptive: increase ratio if stuck
            let base = self.config.destroy_ratio;
            let stuck_factor = (self.restart_manager.non_improving as f64 / 100.0).min(0.3);
            (base + stuck_factor).min(0.9)
        } else {
            self.config.destroy_ratio
        };

        let _destroyed = self.operator.destroy(&mut current, destroy_ratio);
        self.stats.destroy_ops += 1;

        // Repair would be done here using an SMT solver
        // For now, we just record the operation
        self.stats.repair_ops += 1;

        // Check if this is an improvement
        // In a real implementation, we'd evaluate the cost
        let improved = false; // Placeholder

        self.restart_manager.record_iteration(improved);

        if improved {
            self.best_assignment = Some(current);
            self.stats.improvements += 1;
        }

        // Check for restart
        if self.restart_manager.should_restart()
            && self.restart_manager.restart_count() <= self.config.max_restarts
        {
            self.stats.restarts += 1;
            // Restart: randomize or use a different initial solution
        }

        Ok(improved)
    }

    /// Get the best assignment found
    pub fn best_assignment(&self) -> Option<&Assignment> {
        self.best_assignment.as_ref()
    }

    /// Get statistics
    pub fn stats(&self) -> &LnsStats {
        &self.stats
    }

    /// Check if iteration limit reached
    pub fn at_iteration_limit(&self) -> bool {
        self.stats.iterations >= self.config.max_iterations
    }

    /// Check if restart limit reached
    pub fn at_restart_limit(&self) -> bool {
        self.stats.restarts >= self.config.max_restarts
    }

    /// Reset the solver
    pub fn reset(&mut self) {
        self.stats = LnsStats::default();
        self.best_assignment = None;
        self.restart_manager.reset();
    }
}

impl Default for LnsSolver {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
