//! Shared preparation of closed quantifier obligations.
//!
//! Guards define an equisatisfiable extension, so their obligations are
//! unconditional derived assertions. They never enter the user's assertion
//! list. A worklist handles newly closed nested binders without native recursion.

use super::{Solver, binder_row, finite_expand, quant_guard};
use crate::prelude::*;
use crate::solver::trail::TrailOp;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::SortKind;

impl Solver {
    pub(in crate::solver) fn guard_conditional_quantifiers(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> (TermId, Vec<TermId>) {
        let guarded = quant_guard::guard_conditional_quantifiers(
            term,
            manager,
            &mut self.quant.next_skolem_id,
        );
        match guarded {
            Some(guarded) => (guarded.term, guarded.obligations),
            None => (term, Vec::new()),
        }
    }

    pub(in crate::solver) fn assert_quantifier_obligations(
        &mut self,
        obligations: Vec<TermId>,
        manager: &mut TermManager,
    ) {
        let mut pending: Vec<_> = obligations
            .into_iter()
            .rev()
            .map(|term| (term, 0, true))
            .collect();
        let mut processed = 0usize;
        while let Some((term, depth, expand_row)) = pending.pop() {
            processed += 1;
            if processed > 4096 {
                self.asserted.encode_depth_exceeded = true;
                break;
            }
            // A missing definition would leave the fresh guard unconstrained.
            if depth >= 64 || self.term_exceeds_encode_depth(term, manager) {
                self.asserted.encode_depth_exceeded = true;
                continue;
            }
            if expand_row && let Some(row) = self.binder_row_lemma(term, manager) {
                pending.push((row, depth, false));
            }
            let expanded = self.finite_expand_assertion(term, manager).unwrap_or(term);
            let prepared = self.skolemize_asserted_existentials(expanded, manager);
            let (prepared, nested) = self.guard_conditional_quantifiers(prepared, manager);
            let prepared = self.eliminate_nonbool_ite(prepared, manager);
            let prepared = self.abstract_compound_bool_args(prepared, manager);
            let prepared = self.purify_numeric_uf_args(prepared, manager);
            self.register_asserted_quantifiers(prepared, manager);
            self.emit_assertion_clauses(prepared, manager);
            self.link_or_blast_bv_circuits(prepared, manager);
            self.add_arith_diseq_split(prepared, manager);
            pending.extend(nested.into_iter().rev().map(|term| (term, depth + 1, true)));
        }
    }

    pub(super) fn binder_row_lemma(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        if !finite_expand::contains_quantifier(term, manager) {
            return None;
        }
        binder_row::expand_reads_over_writes_under_binders(term, manager)
    }

    /// Preserve a conditional instance's outer guard. Only its definitions
    /// are unconditional; even a top-level binder inside that instance must
    /// be represented by a fresh guard rather than registered as a fact.
    pub(in crate::solver) fn prepare_ground_instance(
        &mut self,
        term: TermId,
        conditional: bool,
        manager: &mut TermManager,
    ) -> TermId {
        let key = (term, conditional);
        if let Some(&prepared) = self.quant.prepared_ground_instances.get(&key) {
            return prepared;
        }
        let mut prepared = self.eliminate_nonbool_ite(term, manager);
        let mut expanded = false;
        if finite_expand::contains_quantifier(prepared, manager) {
            expanded = true;
            prepared = self
                .finite_expand_assertion(prepared, manager)
                .unwrap_or(prepared);
            if !conditional {
                prepared = self.skolemize_asserted_existentials(prepared, manager);
            }
            let guarded = quant_guard::guard_quantifiers(
                prepared,
                manager,
                &mut self.quant.next_skolem_id,
                conditional,
            );
            if let Some(guarded) = guarded {
                prepared = guarded.term;
                self.assert_quantifier_obligations(guarded.obligations, manager);
            }
            if !conditional {
                self.register_asserted_quantifiers(prepared, manager);
            } else if finite_expand::contains_quantifier(prepared, manager) {
                // A cap or an enclosing binder prevented a complete guard.
                self.quant.unowned_quantifier_seen = true;
            }
        }
        // The walk is idempotent (one proxy per argument, its unit journaled
        // and deduplicated), so the cache holds the purified form: a
        // quantifier-free product of the expansion above is purified here
        // too, and a later round must not get the unpurified spelling back.
        let prepared = self.pin_instance_compound_args(prepared, manager);
        if expanded {
            self.quant.prepared_ground_instances.insert(key, prepared);
            self.scopes
                .trail
                .push(TrailOp::GroundInstancePrepared { term, conditional });
        }
        self.register_ground_instance_root(prepared, manager);
        self.pin_instance_constants(prepared, manager);
        prepared
    }

    /// Pin the compound numeric arguments of a quantified function's
    /// applications in an instance into arithmetic, each through a proxy
    /// variable whose defining equality is asserted as its own unguarded
    /// unit; the application keeps the argument it was spelled with.
    ///
    /// [`Self::purify_numeric_uf_args`] runs when an *assertion* is encoded
    /// and, for a function a quantifier mentions, pins its constant arguments
    /// and leaves the compound ones alone.  An instance reaches the encoder
    /// later and takes nothing with it: `(f (- x 1))`, minted by instantiating
    /// at a region neighbour of the guard ground `x`, has an argument that is
    /// neither pinned (not closed) nor purified, is no arithmetic interface
    /// term, and the combination's model-equal probe cannot pair it with the
    /// `2` it denotes under a decided `x = 3` – so the candidate gave the
    /// goal's `(f 2)` and the instance's `(f (- x 1))` different values, and
    /// the function-collision repair paid an Ackermann batch and a re-solve
    /// for a congruence one interface term would have let the probe merge.
    ///
    /// The proxy is the assert-time purifier's own (`numarg!<term>`, so an
    /// argument purified at both times has one name), its unit is journaled
    /// and deduplicated like a datatype lemma, and the walk is idempotent.
    /// Numerals are left to the pin ([`Self::pin_instance_constants`]); a
    /// `Mul` coefficient is never proxied (a coefficient is not an argument
    /// position); a term under a binder is left alone (a proxy is a free
    /// constant, and a definition conjoined into a boundary quantifier's
    /// clause `¬guard ∨ instance` would float under a false guard – hence
    /// units, never a conjunction).
    ///
    /// What the pin buys, and what it does not.  The compound argument
    /// becomes an arithmetic term with a value the tableau assigns through a
    /// variable (`w`), and the unit merges the two in EUF, so an equality the
    /// arithmetic solver derives about the compound is stated about a
    /// variable the encoder can name.  It does not make the combination's
    /// model-equal probe pair the compound with a pinned numeral (the probe
    /// reads application arguments, and `w` is not one): a candidate that
    /// values `(f (- x 1))` and `(f 2)` apart under `x = 3` is still repaired
    /// by the collision repair's Ackermann batch, as before.  It is not a
    /// substitution: the application is not rewritten to `(f w)`, and nothing
    /// is recorded in the arg → proxy map.
    ///
    /// Rewritten, every other reader of the instance
    /// saw a new point – the skolem applications spelled inside the compound,
    /// the congruence between an instance's application and the goal's own
    /// spelling of it, the model's function table – and on AUFLIA/Rodin
    /// `smt5907527023290641156` the search read the instance's `(parity w k)`
    /// and the goal's `(parity e k)` as two points (the unit's equality atom
    /// is an EUF merge only for a theory manager built after it), took 20
    /// instantiation rounds for the one the base takes, and answered
    /// `unknown` (136 G instructions) where the base and z3 answer `unsat`
    /// (1.4 G); the UFLRA cells the rewriting sped up 7–19× are sped up
    /// further without it (`smtlib.620535` 266 M → 8.7 M).
    pub(in crate::solver) fn pin_instance_compound_args(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        use nixie_core::ast::collect_subterms;
        if self.quant.quantifier_uf_funcs.is_empty()
            || finite_expand::contains_quantifier(term, manager)
        {
            // A proxy is a free constant: it cannot replace a subterm under a
            // binder (the purifier's rule).
            return term;
        }
        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        let mut coefficient_consts: FxHashSet<TermId> = FxHashSet::default();
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else { continue };
            if let TermKind::Mul(args) = &t.kind {
                for &a in args {
                    if manager.get(a).is_some_and(|at| {
                        matches!(at.kind, TermKind::IntConst(_) | TermKind::RealConst(_))
                    }) {
                        coefficient_consts.insert(a);
                    }
                }
            }
        }
        let mut pinned: Vec<(TermId, nixie_core::sort::SortId)> = Vec::new();
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else { continue };
            let TermKind::Apply { func, args } = &t.kind else {
                continue;
            };
            if !self.quant.quantifier_uf_funcs.contains(func) {
                continue;
            }
            for &arg in args {
                let Some(at) = manager.get(arg) else { continue };
                let numeric = at.sort == int_sort || at.sort == real_sort;
                let already_shared = matches!(
                    at.kind,
                    TermKind::Var(_)
                        | TermKind::Apply { .. }
                        | TermKind::Select(_, _)
                        | TermKind::Ite(_, _, _)
                        | TermKind::Div(_, _)
                        | TermKind::Mod(_, _)
                        | TermKind::DtSelector { .. }
                );
                let literal = matches!(at.kind, TermKind::IntConst(_) | TermKind::RealConst(_));
                // Numerals stay for the pin (`pin_instance_constants`, as for
                // an expanded range); a `Mul` coefficient is never proxied.
                if numeric
                    && !already_shared
                    && !literal
                    && !coefficient_consts.contains(&arg)
                    && seen.insert(arg)
                {
                    pinned.push((arg, at.sort));
                }
            }
        }
        if pinned.is_empty() {
            return term;
        }
        for (arg, sort) in pinned {
            let v = manager.mk_var(
                &nixie_core::reserved::reserved_name("numarg", &arg.0.to_string()),
                sort,
            );
            let eq = manager.mk_eq(v, arg);
            if !self.dt.axioms.dt_axiom_instances.contains(&eq) {
                self.assert_dt_lemma(eq, manager);
            }
        }
        term
    }

    pub(in crate::solver) fn seed_quantifier_domains(&mut self, manager: &mut TermManager) {
        if !self.quant.has_quantifiers {
            return;
        }
        let mut stack = self.asserted.assertions.clone();
        let mut seen = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            self.seed_binder_sort_witnesses(term, manager);
            if let Some(node) = manager.get(term) {
                stack.extend(nixie_core::ast::traversal::get_children(&node.kind));
            }
        }
    }

    /// Nonempty atomic domains need a ground inhabitant even when the source
    /// declares none. Infinite arithmetic domains retain their existing pools
    /// to avoid closing them under fresh arithmetic/function terms indefinitely.
    pub(super) fn seed_binder_sort_witnesses(
        &mut self,
        quantifier: TermId,
        manager: &mut TermManager,
    ) {
        let Some(node) = manager.get(quantifier) else {
            return;
        };
        let (TermKind::Forall { vars, .. } | TermKind::Exists { vars, .. }) = &node.kind else {
            return;
        };
        let sorts: Vec<_> = vars.iter().map(|&(_, sort)| sort).collect();
        for sort in sorts {
            if !matches!(
                manager.sorts.get(sort).map(|s| &s.kind),
                Some(
                    SortKind::Bool
                        | SortKind::BitVec(_)
                        | SortKind::RoundingMode
                        | SortKind::Uninterpreted(_)
                )
            ) || self.mbqi.has_candidate_of_sort(sort)
            {
                continue;
            }
            let Some(next) = self.quant.next_skolem_id.checked_add(1) else {
                return;
            };
            let name =
                nixie_core::reserved::reserved_name("qwit", &self.quant.next_skolem_id.to_string());
            self.quant.next_skolem_id = next;
            let witness = manager.mk_var(&name, sort);
            self.mbqi.add_candidate(witness, sort);
        }
    }

    /// Record only ground portions of source/instance terms. Axiom-generated
    /// recursive selectors are deliberately excluded to keep expansion finite.
    pub(in crate::solver) fn register_ground_instance_root(
        &mut self,
        term: TermId,
        manager: &TermManager,
    ) {
        if self.quant.ground_instance_roots.contains(&term) {
            return;
        }
        let has_arrays = manager.contains_array_sort(term);
        if has_arrays
            || (manager.sorts.has_datatypes()
                && super::super::dt_axioms::scan_datatype_terms(&[term], manager).is_some())
        {
            self.quant.ground_instance_roots.insert(term);
            self.scopes
                .trail
                .push(TrailOp::GroundInstanceRootAdded { term });
        }
    }

    /// Pin every closed numeric constant that a function application takes as
    /// an argument in a term that reached the encoder after the assert-time
    /// purification walk (a quantifier instance, e-matching lemma, or
    /// finite-range expansion).
    pub(in crate::solver) fn pin_instance_constants(
        &mut self,
        term: TermId,
        manager: &TermManager,
    ) {
        self.pin_constants_except(term, &FxHashSet::default(), manager);
    }

    /// [`Self::pin_instance_constants`] over the applications of `term` that
    /// are not in `except`.
    pub(in crate::solver) fn pin_constants_except(
        &mut self,
        term: TermId,
        except: &FxHashSet<TermId>,
        manager: &TermManager,
    ) {
        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        let mut stack = vec![term];
        let mut visited = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            let Some(node) = manager.get(t) else { continue };
            match &node.kind {
                TermKind::Forall { .. } | TermKind::Exists { .. } => continue,
                TermKind::Apply { args, .. } if !except.contains(&t) => {
                    for &arg in args {
                        let Some(a) = manager.get(arg) else { continue };
                        if (a.sort == int_sort || a.sort == real_sort)
                            && !matches!(a.kind, TermKind::Var(_))
                            && !self.arith_enc.interface_const_pins.contains_key(&arg)
                        {
                            self.pin_interface_const(arg, manager);
                        }
                        stack.push(arg);
                    }
                }
                _ => stack.extend(nixie_core::ast::get_children(&node.kind)),
            }
        }
    }
}
