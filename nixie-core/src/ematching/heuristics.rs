//! Instantiation heuristics for E-matching

use crate::ast::TermId;
#[cfg(not(feature = "std"))]
use crate::prelude::*;

/// Configuration for instantiation heuristics
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct HeuristicConfig {
    /// The heuristic strategy to use
    pub strategy: HeuristicStrategy,
}

/// Heuristic strategy
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum HeuristicStrategy {
    /// Hybrid approach combining greedy and conflict-driven
    Hybrid,
}

#[cfg(test)]
impl Default for HeuristicConfig {
    fn default() -> Self {
        Self {
            strategy: HeuristicStrategy::Hybrid,
        }
    }
}

/// Priority for instantiation
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct InstantiationPriority(pub f64);

/// Trait for instantiation heuristics
pub trait InstantiationHeuristic {
    /// Compute priority for instantiating a quantifier with given instances
    fn compute_priority(&self, quant: TermId, instances: &[TermId]) -> InstantiationPriority;
    /// Select the top instantiations from candidates up to the given limit:
    /// the candidates ranked by [`Self::compute_priority`], highest first,
    /// truncated to `limit`.  Every heuristic ranked them the same way; one
    /// that wants another order overrides this.
    fn select_instantiations(
        &self,
        mut candidates: Vec<(TermId, Vec<TermId>)>,
        limit: usize,
    ) -> Vec<(TermId, Vec<TermId>)> {
        candidates.sort_by(|a, b| {
            let pa = self.compute_priority(a.0, &a.1);
            let pb = self.compute_priority(b.0, &b.1);
            pb.partial_cmp(&pa).unwrap_or(core::cmp::Ordering::Equal)
        });
        candidates.truncate(limit);
        candidates
    }
}

#[cfg(test)]
mod tests;
