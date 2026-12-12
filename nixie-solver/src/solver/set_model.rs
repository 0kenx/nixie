//! Thin orchestrator dispatcher for finite-set and relation model synthesis.
//!
//! The shared set evaluator (`SetView`) and the synthesis pass live in
//! `nixie_theories::set::model`, written against
//! [`nixie_theories::set::model::SetModelHost`] and
//! [`nixie_theories::goal::ModelSink`] (ADR 0027, ADR 0030).

use nixie_core::ast::{TermId, TermManager};
pub(super) use nixie_theories::set::model::SetView;
use nixie_theories::set::reduction::ModelSurvey;

use super::Solver;
use super::types::Model;

impl Solver {
    /// Compose relation compounds a query mentions that the assertion stack
    /// never did.
    pub(crate) fn complete_rel_values(
        &mut self,
        survey: &ModelSurvey,
        model: &mut Model,
        manager: &mut TermManager,
    ) {
        nixie_theories::set::model::complete_rel_values(self, survey, model, manager);
    }

    /// Synthesize finite-set and relation values into `model`.
    pub(super) fn extract_set_model(&mut self, model: &mut Model, manager: &mut TermManager) {
        nixie_theories::set::model::extract_set_model(self, model, manager);
    }

    /// Recompute set query predicates from the installed sets.
    pub(crate) fn complete_set_query(
        &self,
        roots: &[TermId],
        model: &mut Model,
        manager: &mut TermManager,
    ) {
        nixie_theories::set::model::complete_set_query(roots, model, manager);
    }
}
