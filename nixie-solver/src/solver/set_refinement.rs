//! Refine membership congruence for element equalities introduced after set reduction.
//!
//! CVC5 registers SET_MEMBER with its equality engine (theory_sets.cpp).
//! Our assert-time reduction cannot anticipate later datatype/theory equalities.
//! At a candidate, opposite membership values require their elements to differ;
//! assert the guarded congruence theorem and let the owning theories decide it.

use super::Solver;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_sat::LBool;

#[derive(Default)]
struct MembershipPartition {
    positive: Vec<(TermId, TermId)>,
    negative: Vec<(TermId, TermId)>,
}

impl Solver {
    /// `Err` means the deterministic scan budget was exhausted: no Sat claim.
    pub(super) fn refine_set_membership(&mut self, manager: &mut TermManager) -> Result<bool, ()> {
        if !self.sets.has_set_or_bag_terms {
            return Ok(false);
        }
        let mut by_set: BTreeMap<TermId, MembershipPartition> = BTreeMap::new();
        for (&atom, &var) in &self.atoms.term_to_var {
            let Some(TermKind::SetMember(element, set)) = manager.get(atom).map(|n| &n.kind) else {
                continue;
            };
            match self.sat.model_value(var) {
                LBool::True => by_set
                    .entry(*set)
                    .or_default()
                    .positive
                    .push((*element, atom)),
                LBool::False => by_set
                    .entry(*set)
                    .or_default()
                    .negative
                    .push((*element, atom)),
                LBool::Undef => {}
            }
        }
        // Collect before encoding anything: installing a lemma can backtrack
        // the candidate, whose membership assignment must remain one snapshot.
        let mut candidates = Vec::new();
        // Pairs the congruence closure does **not** merge in this candidate.
        // The lemma `x = y => (x in S <=> y in S)` can only refute a model in
        // which `x` and `y` are one value, and every theory-derived equality
        // reaches the closure before a candidate stands: a pair it keeps
        // apart is consistent as it is, and the model builder gives the two
        // elements distinct values (its value-collision repair, `set_model`).
        // A later candidate that merges them gets the lemma then – the
        // refinement runs at every candidate. Skipping the unmerged pairs is
        // what keeps this scan off its budget: the extensionality witnesses
        // of a BMC unrolling are free constants by the dozen, and every
        // positive-negative pair of them was a lemma the search then had to
        // decide false one by one – 3 120 for one set of a three-element
        // powerset, 20 000 in all, and `Unknown` on a satisfiable query
        // (issue #50's shape).
        for (
            _,
            MembershipPartition {
                mut positive,
                mut negative,
            },
        ) in by_set
        {
            positive.sort_unstable();
            negative.sort_unstable();
            for &(x, mx) in &positive {
                for &(y, my) in &negative {
                    if x != y && !self.euf_merged(x, y) {
                        continue;
                    }
                    if candidates.len() >= 20_000 {
                        return Err(());
                    }
                    candidates.push((x, y, mx, my));
                }
            }
        }
        let mut lemmas = Vec::new();
        for (x, y, mx, my) in candidates {
            let same = manager.mk_eq(x, y);
            if same == manager.false_id
                || self
                    .atoms
                    .term_to_var
                    .get(&same)
                    .is_some_and(|&var| self.sat.model_value(var) == LBool::False)
            {
                continue;
            }
            let agrees = manager.mk_eq(mx, my);
            let lemma = manager.mk_implies(same, agrees);
            if lemma == manager.true_id
                || self
                    .atoms
                    .term_to_var
                    .get(&lemma)
                    .is_some_and(|&var| self.sat.model_value(var) == LBool::True)
            {
                continue;
            }
            lemmas.push(lemma);
        }
        for &lemma in &lemmas {
            let lit = self.encode(lemma, manager);
            self.sat.add_clause([lit]);
        }
        // Clauses and encode's memo use the ordinary assertion-scope journals.
        // No independent cache can survive a pop and suppress re-instantiation.
        Ok(!lemmas.is_empty())
    }
}

#[cfg(test)]
mod tests;
