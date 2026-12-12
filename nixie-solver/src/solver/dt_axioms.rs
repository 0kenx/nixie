//! Thin orchestrator dispatcher for ground datatype axiomatisation.
//!
//! The axiom pass and its ledger live in `nixie_theories::datatype::axioms`,
//! written against [`nixie_theories::goal::LemmaSink`] (ADR 0030). This shim
//! builds the root slice from the solver's assertion and lemma journals and
//! hands the pass its scoped [`DatatypeAxiomState`].

#[cfg(not(feature = "std"))]
use crate::prelude::*;
use nixie_core::ast::{TermId, TermManager};
pub(super) use nixie_theories::datatype::axioms::{
    DT_SIZE_MEASURE, DeclInfo, DtScan, resolve_decl, scan_datatype_terms,
};

use super::Solver;

impl Solver {
    /// Collect the assertion, ground-instance and array-axiom roots and scan
    /// them for ground datatype terms.
    pub(super) fn datatype_scan(&self, manager: &TermManager) -> Option<DtScan> {
        if !manager.sorts.has_datatypes() {
            return None;
        }
        let roots = self.datatype_axiom_roots();
        scan_datatype_terms(&roots, manager)
    }

    /// The sorted, deduplicated root set for ground datatype discovery.
    fn datatype_axiom_roots(&self) -> Vec<TermId> {
        let mut roots = self.asserted.assertions.clone();
        roots.extend(self.quant.ground_instance_roots.iter().copied());
        // Extensionality and read-over-write introduce fresh datatype-valued
        // reads. Reuse the scoped array journal; do not feed datatype-generated
        // recursive selectors back into discovery.
        roots.extend(self.arrays.axioms.array_axiom_instances.iter().copied());
        roots.sort_unstable();
        roots.dedup();
        roots
    }

    /// Assert the defining axioms of every datatype term reachable from the
    /// current assertion set.
    pub(super) fn instantiate_dt_axioms(&mut self, manager: &mut TermManager) {
        if !manager.sorts.has_datatypes() {
            return;
        }
        let roots = self.datatype_axiom_roots();
        let mut axioms = core::mem::take(&mut self.dt.axioms);
        axioms.instantiate_dt_axioms(&roots, self, manager);
        self.dt.axioms = axioms;
    }

    /// Encode `lemma` and force it true with a unit clause at the current
    /// assertion level, deduplicated in the datatype axiom ledger.
    pub(super) fn assert_dt_lemma(&mut self, lemma: TermId, manager: &mut TermManager) {
        let mut axioms = core::mem::take(&mut self.dt.axioms);
        axioms.assert_dt_lemma(lemma, self, manager);
        self.dt.axioms = axioms;
    }
}

#[cfg(test)]
mod upstream034_tests;

#[cfg(test)]
mod upstream034_array_witness_discovery;
