//! Aggressive simplification tactic.

use super::core::*;
use crate::ast::{TermId, TermManager};
use crate::error::Result;
use crate::prelude::*;
use crate::simplification::{AggressiveSimplifier, SimplificationConfig};

/// Simplification tactic with more expensive preprocessing rewrites enabled.
pub struct AggressiveSimplifyTactic<'a> {
    manager: &'a mut TermManager,
    config: SimplificationConfig,
}

impl<'a> AggressiveSimplifyTactic<'a> {
    /// Create a new aggressive simplification tactic.
    pub fn new(manager: &'a mut TermManager) -> Self {
        Self {
            manager,
            config: SimplificationConfig { aggressive: true },
        }
    }

    /// Create a tactic with an explicit simplification configuration.
    pub fn with_config(manager: &'a mut TermManager, config: SimplificationConfig) -> Self {
        Self { manager, config }
    }

    /// Apply aggressive simplification to a goal.
    pub fn apply_mut(&mut self, goal: &Goal) -> Result<TacticResult> {
        let mut simplifier = AggressiveSimplifier::new(self.manager, self.config);
        let simplified: Vec<TermId> = goal
            .assertions
            .iter()
            .map(|&term| simplifier.simplify_term(term))
            .collect();

        let true_id = self.manager.mk_true();
        let false_id = self.manager.mk_false();

        if simplified.iter().all(|&term| term == true_id) {
            return Ok(TacticResult::Solved(SolveResult::Sat));
        }
        if simplified.contains(&false_id) {
            return Ok(TacticResult::Solved(SolveResult::Unsat));
        }

        let filtered: Vec<TermId> = simplified
            .into_iter()
            .filter(|&term| term != true_id)
            .collect();

        if filtered == goal.assertions {
            return Ok(TacticResult::NotApplicable);
        }

        Ok(TacticResult::SubGoals(vec![Goal {
            assertions: filtered,
            precision: goal.precision,
        }]))
    }
}

/// Stateless aggressive simplification tactic.
#[derive(Debug, Default)]
pub struct StatelessAggressiveSimplifyTactic;

impl Tactic for StatelessAggressiveSimplifyTactic {
    fn name(&self) -> &str {
        "aggressive-simplify"
    }

    fn apply(&self, _goal: &Goal) -> Result<TacticResult> {
        // Aggressive simplification rewrites terms and therefore needs a
        // `&mut TermManager`. The manager-free path honestly reports
        // NotApplicable rather than returning the goal unchanged. Use
        // `AggressiveSimplifyTactic::apply_mut` (or `create_managed`) for the
        // real transformation.
        Ok(TacticResult::NotApplicable)
    }

    fn description(&self) -> &str {
        "Applies aggressive Boolean and arithmetic simplifications \
         (requires a TermManager; the manager-free path is NotApplicable)"
    }
}

#[cfg(test)]
mod tests;
