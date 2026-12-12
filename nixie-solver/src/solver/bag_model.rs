//! Thin orchestrator dispatcher for finite-bag model synthesis.
//!
//! Count-driven bag assembly and declined-fold synthesis live in
//! `nixie_theories::bag::model`, written against
//! [`nixie_theories::bag::model::BagModelHost`] and
//! [`nixie_theories::goal::ModelSink`] (ADR 0027, ADR 0030). This shim runs
//! the evaluator refutation check on any assertion mentioning a declined fold.

use nixie_core::ast::TermManager;
use nixie_theories::bag::model::BagFoldCheck;

use super::Solver;
use super::types::Model;

impl Solver {
    /// Synthesize bag values from the arithmetic counts and verify any
    /// declined-fold assertions against the resulting model.
    pub(super) fn extract_bag_model(&mut self, model: &mut Model, manager: &mut TermManager) {
        let check: BagFoldCheck =
            nixie_theories::bag::model::extract_bag_model(self, model, manager);
        if !check.unresolvable && check.roots.is_empty() {
            return;
        }
        let mut contradicted = false;
        for &root in &check.roots {
            if let super::model_eval::EvalOutcome::Value(super::EvalVal::Bool(false)) =
                self.eval_in_model_outcome(root, model, manager, 0)
            {
                contradicted = true;
            }
        }
        if check.unresolvable || contradicted {
            self.sets.set_terms_unconstrained = true;
        }
    }
}
