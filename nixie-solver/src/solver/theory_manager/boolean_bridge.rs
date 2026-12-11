//! SAT values of Boolean theory arguments belong to EUF's two-element domain.

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
use super::{Polarity, TheoryManager};
#[cfg(not(feature = "std"))]
use crate::prelude::*;
use nixie_core::ast::TermKind;
use nixie_sat::TheoryCheckResult;

impl TheoryManager<'_> {
    pub(super) fn share_boolean_values_with_euf(&mut self) -> Option<TheoryCheckResult> {
        if !self.theories.euf().has_app_nodes() {
            return None;
        }
        let mut arguments: Vec<_> = self
            .theories
            .euf()
            .app_argument_terms()
            .into_iter()
            .filter(|&term| {
                self.manager
                    .get(term)
                    .is_some_and(|node| node.sort == self.manager.sorts.bool_sort)
            })
            .collect();
        arguments.sort_unstable();
        for term in arguments {
            let constant = match self.manager.get(term).map(|n| &n.kind) {
                Some(TermKind::True) => Some(true),
                Some(TermKind::False) => Some(false),
                _ => None,
            };
            let (value, reason) = if let Some(value) = constant {
                self.tautological_reasons.insert(term);
                (value, term)
            } else {
                let Some(&(lit, Polarity::Both)) =
                    self.tables.boolean_encodings.and_then(|m| m.get(&term))
                else {
                    self.resource_exhausted = true;
                    return Some(TheoryCheckResult::Sat);
                };
                // The live value, not the polarity stamp: `assigned_pol_of`
                // answers for any variable "set at some point", and one the
                // search has since unassigned (a backjump) or never decided
                // (relevancy) still carries its stamp.  A merge by a stale
                // value is a merge nothing on the trail justifies.
                let assigned = self
                    .is_level_assigned(lit.var())
                    .then(|| self.assigned_pol_of(lit.var()))
                    .flatten();
                let Some(assigned) = assigned else {
                    self.resource_exhausted = true;
                    return Some(TheoryCheckResult::Sat);
                };
                let Some(&reason) = self.tables.var_to_term.get(lit.var().index()) else {
                    self.resource_exhausted = true;
                    return Some(TheoryCheckResult::Sat);
                };
                (assigned != lit.is_neg(), reason)
            };
            let node = self.intern_term_for_congruence(term, self.manager);
            let (t, f) = self.ensure_bool_nodes();
            let target = if value { t } else { f };
            if !self.theories.euf().are_equal(node, target)
                && self.theories.euf().merge(node, target, reason).is_err()
            {
                self.resource_exhausted = true;
                return Some(TheoryCheckResult::Sat);
            }
            if let Some(terms) = self.theories.euf().check_conflicts() {
                return Some(self.conflict_from_terms(&terms));
            }
        }
        None
    }
}
