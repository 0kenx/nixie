//! Thin orchestrator dispatcher for the transcendental (δ-ICP) solver.
//!
//! The dPLL ∘ ICP loop, Tseitin encoding, Ackermannization and witness
//! synthesis live in `nixie_theories::trans::dispatch`, written against
//! [`nixie_theories::goal::ModelSink`] (ADR 0030).

use nixie_core::ast::TermManager;
use nixie_theories::goal::DispatchVerdict;
use nixie_theories::trans::TransOptions;
use nixie_theories::trans::dispatch::TransDispatchOutcome;

use super::Solver;
use super::types::{Model, SolverResult};

impl Solver {
    /// Dispatch a transcendental goal to the δ-ICP engine.
    pub(super) fn dispatch_trans_solver(
        &mut self,
        manager: &mut TermManager,
    ) -> Option<SolverResult> {
        let opts = TransOptions {
            delta: (self.config.trans_delta_nanos.max(0) as f64) * 1e-9,
            max_branch_nodes: self.config.trans_max_branches,
            max_propagations: self.config.trans_max_propagations,
        };
        let mut model = Model::new();
        let outcome: TransDispatchOutcome = nixie_theories::trans::dispatch::dispatch_trans(
            &self.asserted.assertions,
            self.asserted.logic.as_deref(),
            opts,
            &mut model,
            manager,
        )?;
        if outcome.answered {
            self.arith_enc.trans_dispatch_answered = true;
        }
        if outcome.delta_sat {
            self.outcome.trans_delta_sat = true;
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

    /// Whether the last answered `Sat` was a δ-satisfiability witness (for
    /// the context layer's `delta-sat` reporting).
    #[must_use]
    pub(crate) fn last_answer_was_delta_sat(&self) -> bool {
        self.outcome.trans_delta_sat
    }
}
