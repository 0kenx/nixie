//! Thin orchestrator dispatcher for string model publication.
//!
//! Ground string solving and model completion live in
//! `nixie_theories::string::model`, written against
//! [`nixie_theories::goal::ModelSink`] (ADR 0027, ADR 0030).

use nixie_core::ast::TermManager;

use super::Solver;
use super::types::Model;

impl Solver {
    /// Decide the ground string fragment by constructing and verifying a
    /// concrete model, publishing it as `self.outcome.model`.
    pub(super) fn ground_string_model_sat(&mut self, manager: &mut TermManager) -> bool {
        let mut model = Model::new();
        if !nixie_theories::string::model::ground_string_model_sat(
            &self.asserted.assertions,
            &mut model,
            manager,
        ) {
            return false;
        }
        self.outcome.model = Some(model);
        true
    }

    /// Fill in the string part of a candidate model built by the CDCL(T) core.
    pub(super) fn extract_string_model(&self, model: &mut Model, manager: &mut TermManager) {
        nixie_theories::string::model::extract_string_model(
            &self.asserted.assertions,
            &self.euf,
            model,
            manager,
        );
    }
}
