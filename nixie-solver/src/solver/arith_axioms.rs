//! Thin orchestrator dispatcher for `div` / `mod` and numeric-`ite` defining
//! axioms.
//!
//! The axiom pass and its ledger live in `nixie_theories::arithmetic::axioms`,
//! written against [`nixie_theories::goal::LemmaSink`] (ADR 0030).

#[cfg(not(feature = "std"))]
use crate::prelude::*;
use nixie_core::ast::{TermId, TermManager};
pub(super) use nixie_theories::arithmetic::axioms::int_constant;

use super::Solver;

impl Solver {
    /// Assert the defining axioms of every internalised `div` / `mod` /
    /// numeric `ite` term that does not have them yet.
    pub(super) fn instantiate_arith_axioms(&mut self, manager: &mut TermManager) {
        if self.arith_enc.arith_terms.is_empty() {
            return;
        }
        // Deterministic order: `arith_terms` is a hash set, and the order in
        // which lemmas enter the SAT core perturbs the search.
        let mut candidates: Vec<TermId> = self.arith_enc.arith_terms.iter().copied().collect();
        candidates.sort_unstable();
        let integer_mode = self.arith.is_integer();
        let expose_wrap_count_signs =
            self.arrays.has_array_ops && self.asserted.features(manager).num_non_linear == 0;
        let mut axioms = core::mem::take(&mut self.arith_enc.axioms);
        axioms.instantiate_arith_axioms(
            &candidates,
            integer_mode,
            expose_wrap_count_signs,
            self,
            manager,
        );
        self.arith_enc.axioms = axioms;
    }
}
