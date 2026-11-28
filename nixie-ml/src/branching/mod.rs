//! ML-Guided Branching Heuristics
//!
//! Learn optimal variable selection and polarity choices from solver history.

mod features;
mod learner;
mod vsids_ml;

pub use features::{BranchingFeatures, FeatureCache, FeatureExtractor};
pub use learner::{BranchingConfig, BranchingLearner, BranchingStats};
pub use vsids_ml::{MLEnhancedVSIDS, VSIDSConfig};
pub mod sat_adapter;
pub use sat_adapter::MLBranchingHeuristic;

/// Variable ID type (re-export from nixie-sat)
pub type VarId = usize;

/// Branching decision
#[derive(Debug, Clone, Copy)]
pub struct BranchingDecision {
    /// Variable to branch on
    pub variable: VarId,
    /// Suggested polarity (true = positive, false = negative)
    pub polarity: bool,
    /// Confidence score
    pub confidence: f64,
}

impl BranchingDecision {
    /// Create a new branching decision
    pub fn new(variable: VarId, polarity: bool, confidence: f64) -> Self {
        Self {
            variable,
            polarity,
            confidence: confidence.clamp(0.0, 1.0),
        }
    }

    /// Check if this decision is confident enough
    pub fn is_confident(&self, threshold: f64) -> bool {
        self.confidence >= threshold
    }
}

/// Feedback for learning
#[derive(Debug, Clone, Copy)]
pub struct BranchingFeedback {
    /// Was the branching decision good? (led to progress)
    pub was_good: bool,
    /// Number of conflicts after this branch
    pub conflicts_after: usize,
    /// Number of propagations after this branch
    pub propagations_after: usize,
    /// Time to next conflict (us)
    pub time_to_conflict_us: u64,
}

impl BranchingFeedback {
    /// Compute a reward score from feedback
    pub fn reward_score(&self) -> f64 {
        if self.was_good {
            // More propagations and fewer conflicts = better
            let prop_score = (1.0 + self.propagations_after as f64).ln();
            let conflict_penalty = (self.conflicts_after as f64) * 0.5;
            (prop_score - conflict_penalty).max(0.0)
        } else {
            0.0
        }
    }
}

#[cfg(test)]
mod tests;
