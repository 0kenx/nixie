//! Refine membership congruence for element equalities introduced after set reduction.
//!
//! CVC5 registers SET_MEMBER with its equality engine (theory_sets.cpp).
//! Our assert-time reduction cannot anticipate later datatype/theory equalities.
//! At a candidate, opposite membership values require their elements to differ;
//! assert the guarded congruence theorem and let the owning theories decide it.
//!
//! The same moment mints the one thing the reduction leaves to a candidate:
//! the differing element of a set equality the candidate **denies**
//! (`Solver::refine_set_disequalities`). Z3 and CVC5 create extensionality
//! witnesses when a disequality is asserted in the search; the eager
//! reduction here creates them for every equality the formula writes, and a
//! transition's disjuncts write one per assigned variable per disjunct. Each
//! witness is an element every set then needs a membership axiom against and
//! every counting sum a summand: eighteen of them for a six-disjunct
//! transition over three set variables, past the counting caps and `Unknown`
//! where the answer is `sat` in a fraction of a second (issue #195). A pair
//! nothing asserts false keeps only its congruence half, and a candidate that
//! denies it is given its difference – at an element the model already has
//! where one differs, as most transitions do, and at a fresh one otherwise.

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
    /// Give every set equality the candidate denies its differing element.
    ///
    /// Returns `true` when a clause was asserted and the search must re-solve.
    /// `Err` is a budget a minted reduction exhausted: no `Sat` claim.
    pub(super) fn refine_set_disequalities(
        &mut self,
        manager: &mut TermManager,
    ) -> Result<bool, ()> {
        if !self.sets.has_set_or_bag_terms || self.sets.set_axiom_budget_fired {
            return Ok(false);
        }
        if self.asserted.assertions.is_empty() {
            return Ok(false);
        }
        let mut roots = self.asserted.assertions.clone();
        roots.extend(self.sets.lazy_set_roots.iter().copied());
        let s = nixie_theories::set::reduction::survey(&roots, manager);
        if s.set_equalities.is_empty() {
            return Ok(false);
        }
        // The value the candidate gives an atom. A membership the builder
        // folds (`e \in \u{2205}` is `false`) has no variable of its own:
        // it is decided by its term.
        let (true_id, false_id) = (manager.true_id, manager.false_id);
        let value = |this: &Self, atom: TermId| -> Option<bool> {
            if atom == true_id {
                return Some(true);
            }
            if atom == false_id {
                return Some(false);
            }
            // An atom the search left unassigned (relevancy) is neither
            // held nor denied: `None`, so a caller that asks "is it false"
            // hears "not known" and mints nothing for it.  Reading it as
            // false minted a witness for every unassigned set equality, each
            // round's clauses naming new sets for the next: a function of
            // sets over six steps spent its pair budget in 0.3 s and
            // answered `unknown` where the plain search answers `sat`.
            this.atoms
                .term_to_var
                .get(&atom)
                .map(|&v| match this.sat.model_value(v) {
                    LBool::True => Some(true),
                    LBool::False => Some(false),
                    LBool::Undef => None,
                })?
        };
        let mut minted: Vec<TermId> = Vec::new();
        let mut seen: FxHashSet<(TermId, TermId)> = FxHashSet::default();
        for &(_, a, b) in &s.set_equalities {
            if a == b {
                continue;
            }
            let (a, b) = if a.0 < b.0 { (a, b) } else { (b, a) };
            if !seen.insert((a, b)) {
                continue;
            }
            if value(self, manager.mk_eq(a, b)) != Some(false) {
                continue;
            }
            let Some(es) = nixie_theories::set::reduction::element_sort(a, manager) else {
                continue;
            };
            // Served by an element the model already has, at which the two
            // differ: the usual case for a transition's untaken disjuncts,
            // whose assigned sets differ from the taken one's at the element
            // that disjunct adds or removes.
            let empty: Vec<TermId> = Vec::new();
            let served = s.elements.get(&es).unwrap_or(&empty).iter().any(|&e| {
                let in_a = value(self, manager.mk_set_member(e, a));
                let in_b = value(self, manager.mk_set_member(e, b));
                matches!(
                    (in_a, in_b),
                    (Some(true), Some(false)) | (Some(false), Some(true))
                )
            });
            if served {
                continue;
            }
            let k = nixie_theories::set::reduction::pair_witness(manager, es, a, b);
            let ka = manager.mk_set_member(k, a);
            let kb = manager.mk_set_member(k, b);
            let same = manager.mk_eq(a, b);
            let differs = manager.mk_xor(ka, kb);
            let clause = manager.mk_or([same, differs]);
            // A witness this pair already has is in force: its clause is a
            // root, so its memberships are defined and the candidate would
            // have been served. Minting it again would never end.
            if self.sets.lazy_set_roots.contains(&clause) || minted.contains(&clause) {
                continue;
            }
            minted.push(clause);
        }
        if minted.is_empty() {
            return Ok(false);
        }
        if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::DEBUG) {
            let printer = nixie_core::smtlib::Printer::new(manager);
            for &clause in &minted {
                tracing::debug!(target: "nixie_solver::sets",
                    "[set-reduction] lazy witness: {}", printer.print_term(clause));
            }
        }
        self.scopes
            .trail
            .push(super::trail::TrailOp::LazySetRootsLen {
                len: self.sets.lazy_set_roots.len(),
            });
        self.sets.lazy_set_roots.extend(minted.iter().copied());
        roots.extend(minted.iter().copied());
        // The reduction over the enlarged element list: the witness's
        // membership definitions, its summands in the counting equations
        // (each over its own slack, consistent with the earlier ones, which
        // the new list extends), its congruence.
        let caps = self.set_caps();
        let reduction = nixie_theories::set::reduction::reduce(&roots, manager, &caps);
        if reduction.incomplete {
            self.sets.set_terms_unconstrained = true;
        }
        if reduction.axiom_budget {
            self.sets.set_axiom_budget_fired = true;
        }
        self.scopes.trail.push(super::trail::TrailOp::SetAxiomsLen {
            len: self.sets.asserted_set_axioms.len(),
        });
        for axiom in minted.iter().copied().chain(reduction.axioms) {
            if axiom == manager.true_id || !self.sets.asserted_set_axiom_set.insert(axiom) {
                continue;
            }
            self.sets.asserted_set_axioms.push(axiom);
            let lit = self.encode(axiom, manager);
            self.sat.add_clause([lit]);
        }
        Ok(true)
    }
}

impl Solver {
    /// The arithmetic model's exact value of a numeric element (through a
    /// purification proxy where the term has one); `None` for any other sort.
    fn arith_point(&self, t: TermId, manager: &TermManager) -> Option<num_rational::BigRational> {
        let sort = manager.get(t)?.sort;
        if sort != manager.sorts.int_sort && sort != manager.sorts.real_sort {
            return None;
        }
        self.arith.value_exact(t).or_else(|| {
            self.arith_enc
                .arith_purify
                .proxy_of(t)
                .and_then(|p| self.arith.value_exact(p))
        })
    }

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
        let mut points: FxHashMap<TermId, Option<num_rational::BigRational>> = FxHashMap::default();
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
        //
        // An arithmetic value is the exception: the tableau never tells the
        // closure that two terms came out equal, and a term an arithmetic
        // atom constrains is one the model builder may not move. `y ∈ p \ {x}`
        // beside `r ⊆ p` put `y` and the subset's witness at one value, the
        // one a member of `p` and the other not, with an order atom on each:
        // the builder declined the sort and the answer was `unknown`. The
        // pairs the arithmetic model co-locates get the lemma, as a
        // model-based theory combination proposes an equality between
        // shared terms whose values agree, and the search separates them.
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
            // Each element's value once per set, not once per pair: the
            // pair scan is quadratic and runs at every candidate.
            for &(e, _) in positive.iter().chain(&negative) {
                points
                    .entry(e)
                    .or_insert_with(|| self.arith_point(e, manager));
            }
            for &(x, mx) in &positive {
                for &(y, my) in &negative {
                    let coincide = matches!(
                        (points.get(&x), points.get(&y)),
                        (Some(Some(a)), Some(Some(b))) if a == b
                    );
                    if x != y && !coincide && !self.euf_merged(x, y) {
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
