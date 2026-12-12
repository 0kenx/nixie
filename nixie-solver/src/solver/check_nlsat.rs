//! Thin orchestrator dispatcher for nonlinear arithmetic (NLSAT/NIA/NRA).
//!
//! Backend selection, early definite-conflict scanning (`check_nonlinear_constraints`)
//! and witness validation/population live in `nixie_theories::nlsat::dispatch`,
//! written against [`nixie_theories::goal::ModelSink`] (ADR 0030).

use nixie_core::ast::TermManager;
#[cfg(test)]
use nixie_theories::nlsat::dispatch::big_rational_to_real_term;
use nixie_theories::nlsat::dispatch::{
    NlBackend, check_nonlinear_constraints, is_open_logic, populate_nl_model, select_nl_backend,
};
use nixie_theories::nlsat::{
    NlDispatchResult, NlSatModel, dispatch_nia_constraints, dispatch_nra_constraints,
};
#[cfg(test)]
use num_rational::{BigRational, Rational64};

use super::Solver;
use super::types::{Model, SolverResult};

impl Solver {
    /// Dispatch nonlinear arithmetic assertions to the NIA/NRA polynomial
    /// solver (or the NIA-over-LP relaxation engine first).
    pub(super) fn dispatch_nl_solver(&mut self, manager: &mut TermManager) -> Option<SolverResult> {
        let backend = self.nl_backend(manager)?;
        tracing::debug!(target: "nixie_solver::nl_route", ?backend, "dispatching nonlinear arithmetic");

        self.outcome.nl_algebraic_values.clear();

        if matches!(backend, NlBackend::Nia)
            && let Some(verdict) = self.dispatch_nla_relaxation(manager)
        {
            return Some(verdict);
        }

        let original_stores = nixie_theories::ania_ground::assertions_contain_store(
            &self.asserted.certificate_assertions,
            manager,
        );
        let result = match backend {
            NlBackend::Nia => {
                // Purify the entire stack together. A linear bound on a read
                // and a product involving that read must use the same proxy,
                // regardless of assertion order or incremental scopes.
                let purified;
                let assertions = if self
                    .asserted
                    .logic
                    .as_deref()
                    .and_then(|l| super::logic_contract::lookup(l).ok().flatten())
                    .is_some_and(|spec| spec.defer_array_purification())
                {
                    purified = self
                        .asserted
                        .assertions
                        .iter()
                        .map(|&term| {
                            super::purify_arith::purify_assertion(
                                term,
                                manager,
                                &mut self.arith_enc.arith_purify,
                            )
                            .term
                        })
                        .collect::<Vec<_>>();
                    &purified
                } else {
                    &self.asserted.assertions
                };
                let roots = if original_stores {
                    &self.asserted.certificate_assertions
                } else {
                    assertions
                };
                let result = dispatch_nia_constraints(
                    roots,
                    manager,
                    true,
                    self.config.nonlinear_model_search,
                    &self.config.theory_knobs,
                );
                if result.is_none() && original_stores {
                    dispatch_nia_constraints(
                        assertions,
                        manager,
                        true,
                        self.config.nonlinear_model_search,
                        &self.config.theory_knobs,
                    )
                } else {
                    result
                }
            }
            NlBackend::Nra => dispatch_nra_constraints(&self.asserted.assertions, manager),
        }?;

        match result {
            NlDispatchResult::Sat(nl_model) => {
                debug_assert!(
                    nl_model.algebraic.is_empty() || nl_model.assignments.is_empty(),
                    "the nonlinear dispatcher populated both witness channels \
                     for one Sat; they are alternatives, not layers"
                );
                if nl_model.algebraic.is_empty() {
                    if !self.install_nl_model(nl_model, manager) {
                        return None;
                    }
                } else {
                    self.outcome.nl_algebraic_values = nl_model.algebraic;
                }
                Some(SolverResult::Sat)
            }
            NlDispatchResult::Unsat => Some(SolverResult::Unsat),
        }
    }

    /// Resolve which NL backend to run based on active assertion content and
    /// declared logic.
    fn nl_backend(&mut self, manager: &TermManager) -> Option<NlBackend> {
        if self.asserted.features(manager).num_non_linear == 0 {
            return None;
        }
        let logic = self.asserted.logic.as_deref().unwrap_or("ALL");
        let explicit_nl = crate::solver::logic_contract::lookup(logic)
            .ok()
            .flatten()
            .filter(|spec| spec.arith && spec.nonlinear)
            .map(|spec| spec.integer);
        select_nl_backend(
            &self.asserted.assertions,
            explicit_nl,
            is_open_logic(logic),
            manager,
        )
    }

    /// Install an NL-dispatch model into `self.outcome.model`, verifying it
    /// against both exact `BigRational` evaluation and the solver's
    /// certificate-assertion evaluator after definition recovery.
    fn install_nl_model(&mut self, nl_model: NlSatModel, manager: &mut TermManager) -> bool {
        let mut model = Model::new();
        if !populate_nl_model(nl_model, &self.asserted.assertions, &mut model, manager) {
            return false;
        }
        let previous = self.outcome.model.replace(model);
        self.recover_ground_model_definitions(manager);
        if self.outcome.model.as_ref().is_some_and(|model| {
            self.asserted.certificate_assertions.iter().any(|&term| {
                matches!(
                    self.eval_under_interpretation(term, model, manager)
                        .value_owned(),
                    Some(super::EvalVal::Bool(false))
                )
            })
        }) {
            self.outcome.model = previous;
            return false;
        }
        true
    }

    /// Check nonlinear arithmetic constraints for early definite UNSAT.
    pub(super) fn check_nonlinear_constraints(&self, manager: &TermManager) -> bool {
        let logic = self.asserted.logic.as_deref().unwrap_or("ALL");
        let explicit_nl = crate::solver::logic_contract::lookup(logic)
            .ok()
            .flatten()
            .is_some_and(|spec| spec.arith && spec.nonlinear);
        check_nonlinear_constraints(
            &self.asserted.assertions,
            explicit_nl,
            is_open_logic(logic),
            manager,
        )
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod publication_numeric_regressions;
