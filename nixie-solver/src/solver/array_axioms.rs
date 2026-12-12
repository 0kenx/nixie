//! Thin orchestrator dispatcher for lazy array-theory axiom instantiation.
//!
//! The axiom builders, structure collector, separation logic and ledger live
//! in `nixie_theories::array::axioms`, written against
//! [`nixie_theories::array::axioms::ArrayAxiomHost`] (ADR 0030). This shim
//! wires the solver's scoped state into the pass and keeps the script-level
//! regression tests beside the orchestrator that runs them.

use nixie_core::ast::{TermId, TermManager};
pub(crate) use nixie_theories::array::axioms::{const_array_default, is_extensionality_witness};

use super::Solver;

impl Solver {
    /// Discover arrays below every ground operator, including opaque UF and BV
    /// applications.
    pub(super) fn mark_array_ops(&mut self, root: TermId, manager: &TermManager) {
        nixie_theories::array::axioms::mark_array_ops(
            root,
            &mut self.arrays.has_array_ops,
            &self.arrays.array_free_memo,
            manager,
        );
    }

    /// One round of lazy array-axiom instantiation against the current
    /// candidate model.
    pub(super) fn instantiate_array_axioms(&mut self, manager: &mut TermManager) -> bool {
        let mut axioms = core::mem::take(&mut self.arrays.axioms);
        let added = axioms.instantiate_array_axioms(self, manager);
        self.arrays.axioms = axioms;
        added
    }
}

#[cfg(test)]
mod store_self_read_tests;

#[cfg(test)]
mod conditional_alias_tests;
