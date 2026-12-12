//! Thin orchestrator dispatcher for mod-2 parity lemmas.
//!
//! The GF(2) elimination, column classification, state and lemma driver live
//! in `nixie_theories::arithmetic::parity`, written against
//! [`nixie_theories::arithmetic::parity::ParityHost`] (ADR 0030).

use nixie_core::ast::TermManager;
pub(crate) use nixie_theories::arithmetic::parity::IteDef;

use super::Solver;

impl Solver {
    /// Derive and assert mod-2 parity lemmas if the assertion basis changed
    /// since the last derivation.
    pub(super) fn derive_parity_lemmas(&mut self, manager: &mut TermManager) {
        let mut parity = core::mem::take(&mut self.parity);
        parity.derive_parity_lemmas(self, manager);
        self.parity = parity;
    }
}
