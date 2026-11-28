//! Agility tracking for adaptive restarts
//!
//! Agility measures how often variable assignments flip between conflicts.
//! This metric is used in modern SAT solvers like Glucose to make adaptive
//! restart decisions. High agility indicates diverse exploration, while low
//! agility suggests the solver might be stuck in a local search area.
//!
//! References:
//! - "Refining Restarts Strategies for SAT and UNSAT" (Glucose)
//! - "Improving Glucose for Incremental SAT Solving"

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
#[cfg(not(feature = "std"))]
use crate::prelude::*;
/// Statistics for agility tracking
#[derive(Debug, Clone, Default)]
pub struct AgilityStats {
    /// Current agility value (0.0 to 1.0)
    pub current_agility: f64,
    /// Number of flips detected
    pub total_flips: u64,
    /// Number of assignments tracked
    pub total_assignments: u64,
    /// Minimum agility observed
    pub min_agility: f64,
    /// Maximum agility observed
    pub max_agility: f64,
}

impl AgilityStats {}
/// The statistics as [`core::fmt::Display`] renders them, for a caller that
/// wants them on stdout: `tracing::info!("{stats}")`. The library itself writes
/// to no stream (issue #56).
impl core::fmt::Display for AgilityStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        writeln!(f, "Agility Statistics:")?;
        writeln!(f, "  Current agility: {:.4}", self.current_agility)?;
        writeln!(f, "  Total flips: {}", self.total_flips)?;
        writeln!(f, "  Total assignments: {}", self.total_assignments)?;
        writeln!(f, "  Min agility: {:.4}", self.min_agility)?;
        writeln!(f, "  Max agility: {:.4}", self.max_agility)?;
        if self.total_assignments > 0 {
            let flip_rate = self.total_flips as f64 / self.total_assignments as f64;
            writeln!(f, "  Overall flip rate: {:.4}", flip_rate)?;
        }
        Ok(())
    }
}

/// Agility tracker
///
/// Tracks assignment flip rate using exponential moving average.
/// Agility close to 1.0 indicates high diversity (many flips),
/// while agility close to 0.0 indicates stability (few flips).
#[derive(Debug)]
pub struct AgilityTracker {
    /// Exponential moving average of flip rate
    agility: f64,
    /// Decay factor for exponential moving average (0.0 to 1.0)
    /// Higher values make agility more responsive to recent behavior
    decay: f64,
    /// Last assignment for each variable (to detect flips)
    last_assignment: Vec<Option<bool>>,
    /// Statistics
    stats: AgilityStats,
}

impl Default for AgilityTracker {
    fn default() -> Self {
        Self::new()
    }
}

impl AgilityTracker {
    /// Create a new agility tracker with default decay
    ///
    /// Default decay is 0.9999, which gives a smoothly changing agility metric
    #[must_use]
    pub fn new() -> Self {
        Self {
            agility: 0.0,
            decay: 0.9999,
            last_assignment: Vec::new(),
            stats: AgilityStats {
                current_agility: 0.0,
                total_flips: 0,
                total_assignments: 0,
                min_agility: 1.0,
                max_agility: 0.0,
            },
        }
    }

    /// Create with custom decay factor
    ///
    /// Decay should be in range (0.0, 1.0):
    /// - Higher values (e.g., 0.9999) make agility change slowly
    /// - Lower values (e.g., 0.99) make agility more responsive
    #[must_use]
    pub fn with_decay(decay: f64) -> Self {
        Self {
            agility: 0.0,
            decay: decay.clamp(0.0, 1.0),
            last_assignment: Vec::new(),
            stats: AgilityStats {
                current_agility: 0.0,
                total_flips: 0,
                total_assignments: 0,
                min_agility: 1.0,
                max_agility: 0.0,
            },
        }
    }

    /// Resize for new number of variables
    pub fn resize(&mut self, num_vars: usize) {
        self.last_assignment.resize(num_vars, None);
    }

    /// Record a variable assignment
    ///
    /// Updates agility based on whether this assignment differs from the last
    pub fn record_assignment(&mut self, var: usize, value: bool) {
        // Ensure we have space
        if var >= self.last_assignment.len() {
            self.last_assignment.resize(var + 1, None);
        }

        self.stats.total_assignments += 1;

        // Check if this is a flip from last assignment
        let is_flip = match self.last_assignment[var] {
            Some(last_value) => last_value != value,
            None => false, // First assignment, not a flip
        };

        // Update exponential moving average
        // agility = decay * agility + (1 - decay) * flip_indicator
        // where flip_indicator is 1.0 for flip, 0.0 for no flip
        let flip_value = if is_flip { 1.0 } else { 0.0 };
        self.agility = self.decay * self.agility + (1.0 - self.decay) * flip_value;

        if is_flip {
            self.stats.total_flips += 1;
        }

        // Store current assignment
        self.last_assignment[var] = Some(value);

        // Update stats
        self.stats.current_agility = self.agility;
        self.stats.min_agility = self.stats.min_agility.min(self.agility);
        self.stats.max_agility = self.stats.max_agility.max(self.agility);
    }

    /// Get current agility value (0.0 to 1.0)
    ///
    /// Values closer to 1.0 indicate high flip rate (diverse exploration)
    /// Values closer to 0.0 indicate low flip rate (focused exploration)
    #[must_use]
    pub fn agility(&self) -> f64 {
        self.agility
    }

    /// Check if agility is high (above threshold)
    ///
    /// Typical threshold is 0.2-0.3 for restart decisions
    #[must_use]
    pub fn is_high(&self, threshold: f64) -> bool {
        self.agility > threshold
    }

    /// Check if agility is low (below threshold)
    #[must_use]
    pub fn is_low(&self, threshold: f64) -> bool {
        self.agility < threshold
    }

    /// Get statistics
    #[must_use]
    pub fn stats(&self) -> &AgilityStats {
        &self.stats
    }

    /// Reset agility to initial state
    pub fn reset(&mut self) {
        self.agility = 0.0;
        self.last_assignment.clear();
        self.stats = AgilityStats {
            current_agility: 0.0,
            total_flips: 0,
            total_assignments: 0,
            min_agility: 1.0,
            max_agility: 0.0,
        };
    }

    /// Clear assignment history (keeps agility value)
    pub fn clear_assignments(&mut self) {
        self.last_assignment.fill(None);
    }
}

#[cfg(test)]
mod tests;
