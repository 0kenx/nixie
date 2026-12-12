//! Thin orchestrator dispatcher for eager finite-field solving (`QF_FF` /
//! `QF_UFFF`).
//!
//! The conjunctive Gröbner/FindZero driver, the DPLL(FF) loop, the polite
//! `QF_UFFF` loop and the conservative presence survey live in
//! `nixie_theories::ff_theory::{dispatch, presence}`, written against
//! [`nixie_theories::goal::ModelSink`] (ADR 0030).

use nixie_core::ast::TermManager;
use nixie_theories::ff_theory::dispatch::FfDispatchOutcome;
use nixie_theories::goal::DispatchVerdict;

use super::Solver;
use super::types::{Model, SolverResult};

impl Solver {
    /// Decide a quantifier-free `QF_FF` / `QF_UFFF` goal eagerly.
    pub(super) fn dispatch_ff_solver(&mut self, manager: &mut TermManager) -> Option<SolverResult> {
        let mut model = Model::new();
        let outcome: FfDispatchOutcome = nixie_theories::ff_theory::dispatch::dispatch_ff(
            &self.asserted.assertions,
            self.quant.has_quantifiers,
            &mut model,
            manager,
        )?;
        if outcome.update_certificate {
            self.ff.ff_certificate = outcome.certificate;
        }
        match outcome.verdict {
            DispatchVerdict::Sat => {
                self.outcome.model = Some(model);
                Some(SolverResult::Sat)
            }
            DispatchVerdict::Unsat => Some(SolverResult::Unsat),
            DispatchVerdict::Unknown => Some(SolverResult::Unknown),
        }
    }
}
