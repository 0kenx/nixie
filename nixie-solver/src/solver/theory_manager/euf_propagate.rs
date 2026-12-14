//! Eager EUF internalization and equality-atom theory propagation.
//!
//! Z3 internalizes every UF term into the e-graph when the formula is asserted
//! (`euf_egraph::mk`), so congruence can fire on applications the SAT core has
//! not yet assigned.  Nixie previously interned a term only when its equality
//! atom was assigned, so `a = b` could not force `(= (f a) (f b))` until SAT
//! branched on that atom.
//!
//! Propagation is *watch-based* (see `EufSolver::watch_eq_atom`): every
//! equality atom is registered on the e-graph classes of its two endpoints, so
//! a merge (or a fresh asserted disequality between the classes) revisits only
//! the atoms whose sides' classes actually changed – the Nixie analogue of Z3
//! keeping `=`-applications as e-graph parents, where a merge re-inserts the
//! parents and `add_literal` propagates the equality atom's value.  The
//! previous implementation cloned and rescanned the *entire* atom list after
//! every merge, which dominated QF_UF runtime on all-different-heavy inputs.
//! An unexplainable fact is skipped, never fabricated.

use super::TheoryManager;
use super::state::LazyEqJustification;
use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_sat::{Lit, TheoryCheckResult, Var};
use smallvec::SmallVec;

impl TheoryManager<'_> {
    pub(super) fn unique_uf_func_count(&self) -> usize {
        let mut funcs: FxHashSet<u32> = FxHashSet::default();
        let mut stack: Vec<TermId> = Vec::new();
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        for &(_, l, r, _) in &self.euf_eq_atoms {
            stack.push(l);
            stack.push(r);
        }
        for &(_, t) in &self.euf_bool_atoms {
            stack.push(t);
        }
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Some((func, args)) = Self::intern_operands(t, self.manager) {
                funcs.insert(func);
                stack.extend(args.iter().copied());
            }
        }
        funcs.len()
    }

    pub(super) fn intern_all_euf_terms(&mut self) {
        let manager = self.manager;
        let mut endpoints: Vec<TermId> = Vec::with_capacity(
            self.euf_eq_atoms.len().saturating_mul(2) + self.euf_bool_atoms.len(),
        );
        for &(_, l, r, _) in &self.euf_eq_atoms {
            endpoints.push(l);
            endpoints.push(r);
        }
        for &(_, t) in &self.euf_bool_atoms {
            endpoints.push(t);
        }
        for term in endpoints {
            let _ = self.intern_term_for_congruence(term, manager);
        }
    }

    /// Register an e-graph watch for every equality/disequality atom, on the
    /// classes of its two endpoints.  After this, merges and fresh disequality
    /// assertions enqueue exactly the atoms whose forced value may have
    /// changed; see [`Self::drain_forced_eq_atoms`].
    pub(super) fn register_eq_atom_watches(&mut self) {
        for &(var, lhs, rhs, is_eq) in &self.euf_eq_atoms {
            let (Some(nl), Some(nr)) = (
                self.theories.euf().term_to_node(lhs),
                self.theories.euf().term_to_node(rhs),
            ) else {
                continue;
            };
            self.theories.euf().watch_eq_atom(nl, nr, var, is_eq);
        }
    }

    /// Record a scoped on-demand EUF justification for `var` -> `lit`, trailed
    /// on `self.memo.lazy_eq_trail` so `pop_theory_scope` restores the prior
    /// slot on backtrack.
    pub(super) fn record_lazy_eq_justification(
        &mut self,
        var: Var,
        lit: Lit,
        just: LazyEqJustification,
    ) {
        let idx = var.index();
        if idx >= self.memo.lazy_eq_reasons.len() {
            self.memo.lazy_eq_reasons.resize(idx + 1, None);
        }
        let prev = core::mem::replace(&mut self.memo.lazy_eq_reasons[idx], Some((lit, just)));
        self.memo.lazy_eq_trail.push((var, prev));
    }

    /// Expand a previously recorded on-demand EUF propagation justification
    /// into its antecedent literals (in **TRUE** form on the trail, issue #146).
    pub(super) fn explain_lazy_eq_propagation(&mut self, lit: Lit) -> Option<SmallVec<[Lit; 8]>> {
        let var = lit.var();
        let (stored_lit, just) = self.memo.lazy_eq_reasons.get(var.index())?.as_ref()?.clone();
        if stored_lit != lit {
            return None;
        }
        let reasons = match just {
            LazyEqJustification::Materialized(lits) => return Some(lits),
            LazyEqJustification::Equal { a, b } => self.theories.euf().try_explain_eq(a, b)?,
            LazyEqJustification::Diseq {
                a,
                b,
                side_a,
                side_b,
                diseq_reason,
            } => self
                .theories
                .euf()
                .try_explain_diseq_witness(a, b, side_a, side_b, diseq_reason)?,
            LazyEqJustification::ValueApart { a, wa, b, wb } => self
                .theories
                .euf()
                .try_explain_value_apart_witness(a, wa, b, wb)?,
        };
        let reason_lits = self.terms_to_propagation_reason(&reasons)?;
        let filtered: SmallVec<[Lit; 8]> =
            reason_lits.into_iter().filter(|l| l.var() != var).collect();
        Some(filtered)
    }

    /// Convert the atoms whose endpoints the e-graph just made equal or proven
    /// disequal into SAT propagations.
    ///
    /// In normal (uncertified, non-proof) search at `current_level > 0`, records
    /// an O(1) on-demand [`LazyEqJustification`] per forced atom and returns
    /// [`TheoryCheckResult::LazyPropagated`] without walking the proof forest
    /// (issue #146).  Direct tautological level-0 units (`a == b`, ground value
    /// apartness `a == wa && b == wb`, or a direct tautological disequality)
    /// still surface via [`TheoryCheckResult::Propagated`] with empty reasons so
    /// the SAT core pins them at level 0.  Certified / proof mode and level-0
    /// sweeps keep the eager [`TheoryCheckResult::Propagated`] path unchanged.
    pub(super) fn drain_forced_eq_atoms(&mut self) -> Option<(TheoryCheckResult, usize)> {
        let forced = self.theories.euf().drain_forced_eq_atoms();
        if forced.is_empty() {
            return None;
        }
        if self.round.record_lemmas || self.sat.current_level == 0 {
            let mut props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
            for w in forced {
                if self.is_level_assigned(w.var) {
                    continue;
                }
                if let Some((lit, reasons)) = self.forced_eq_lit(w.var, w.a, w.b, w.is_eq) {
                    props.push((lit, reasons));
                }
            }
            let n = props.len();
            return if n == 0 {
                None
            } else {
                Some((TheoryCheckResult::Propagated(props), n))
            };
        }

        let mut lazy_lits: Vec<Lit> = Vec::new();
        let mut units: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        for w in forced {
            if self.is_level_assigned(w.var) {
                continue;
            }
            let (sides_equal, just_or_unit) =
                if self.theories.euf().are_equal_immutable(w.a, w.b) {
                    if w.a == w.b {
                        (true, None)
                    } else {
                        (true, Some(LazyEqJustification::Equal { a: w.a, b: w.b }))
                    }
                } else if let Some((side_a, side_b, diseq_reason)) =
                    self.theories.euf().diseq_witness_for(w.a, w.b)
                {
                    if w.a == side_a
                        && w.b == side_b
                        && (diseq_reason.raw() == 0
                            || self.tautological_reasons.contains(&diseq_reason))
                    {
                        (false, None)
                    } else {
                        (
                            false,
                            Some(LazyEqJustification::Diseq {
                                a: w.a,
                                b: w.b,
                                side_a,
                                side_b,
                                diseq_reason,
                            }),
                        )
                    }
                } else if let Some((wa, wb)) = self.theories.euf().value_apart_witness(w.a, w.b) {
                    if w.a == wa && w.b == wb {
                        (false, None)
                    } else {
                        (
                            false,
                            Some(LazyEqJustification::ValueApart {
                                a: w.a,
                                wa,
                                b: w.b,
                                wb,
                            }),
                        )
                    }
                } else {
                    continue;
                };
            let lit = match (w.is_eq, sides_equal) {
                (true, true) | (false, false) => Lit::pos(w.var),
                (true, false) | (false, true) => Lit::neg(w.var),
            };
            match just_or_unit {
                None => units.push((lit, SmallVec::new())),
                Some(just) => {
                    self.record_lazy_eq_justification(w.var, lit, just);
                    lazy_lits.push(lit);
                }
            }
        }
        if !units.is_empty() {
            let n = units.len();
            Some((TheoryCheckResult::Propagated(units), n))
        } else if !lazy_lits.is_empty() {
            let n = lazy_lits.len();
            Some((TheoryCheckResult::LazyPropagated(lazy_lits), n))
        } else {
            None
        }
    }

    fn forced_eq_lit(
        &mut self,
        var: Var,
        nl: u32,
        nr: u32,
        is_eq: bool,
    ) -> Option<(Lit, SmallVec<[Lit; 8]>)> {
        let (sides_equal, reasons) = if self.theories.euf().are_equal_immutable(nl, nr) {
            (true, self.cheap_eq_reason(nl, nr)?)
        } else if self.theories.euf().are_proven_disequal(nl, nr) {
            // A value-apart pair needs its *reason*: the apartness of two
            // ground constants is tautological (empty justification, a
            // legitimate level-0 fact), but a class that acquired its value
            // through an assigned equality's merge is apart only *modulo that
            // merge* – the explanation must cite it
            // (`EufSolver::try_explain_value_apart`).  An empty justification
            // for the conditional form pins a branch choice as a permanent
            // level-0 unit, which a later `check` (or an intra-search
            // backtrack) then falsely refutes.
            let explained = self
                .theories
                .euf()
                .try_explain_diseq(nl, nr)
                .or_else(|| self.theories.euf().try_explain_value_apart(nl, nr));
            (false, explained?)
        } else {
            return None;
        };
        let reason_lits = self.terms_to_propagation_reason(&reasons)?;
        let lit = match (is_eq, sides_equal) {
            (true, true) | (false, false) => Lit::pos(var),
            (true, false) | (false, true) => Lit::neg(var),
        };
        let reason_lits: SmallVec<[Lit; 8]> =
            reason_lits.into_iter().filter(|l| l.var() != var).collect();
        Some((lit, reason_lits))
    }

    fn cheap_eq_reason(&mut self, a: u32, b: u32) -> Option<Vec<TermId>> {
        if a == b {
            return Some(Vec::new());
        }
        if let (Some(fa), Some(fb)) = (
            self.theories.euf().node_func(a),
            self.theories.euf().node_func(b),
        ) && fa == fb
            && let (Some(aa), Some(ab)) = (
                self.theories.euf().node_args(a).cloned(),
                self.theories.euf().node_args(b).cloned(),
            )
            && aa.len() == ab.len()
        {
            let mut reasons = Vec::new();
            let mut ok = true;
            for (&x, &y) in aa.iter().zip(ab.iter()) {
                if self.theories.euf().are_equal_immutable(x, y) {
                    reasons.extend(self.theories.euf().try_explain_eq(x, y)?);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Some(reasons);
            }
        }
        self.theories.euf().try_explain_eq(a, b)
    }

    fn terms_to_propagation_reason(&self, terms: &[TermId]) -> Option<SmallVec<[Lit; 8]>> {
        let mut out: SmallVec<[Lit; 8]> = SmallVec::new();
        let mut pending: Vec<TermId> = terms.to_vec();
        let mut expanded: FxHashSet<TermId> = FxHashSet::default();
        let mut emitted: FxHashSet<Var> = FxHashSet::default();
        while let Some(term) = pending.pop() {
            if let Some(&var) = self.tables.term_to_var.get(&term) {
                if !self.reason_literal_is_live(term) {
                    return None;
                }
                if emitted.insert(var) {
                    let lit = match self.assigned_pol_of(var) {
                        Some(true) => Lit::pos(var),
                        Some(false) => Lit::neg(var),
                        None => return None,
                    };
                    out.push(lit);
                }
                continue;
            }
            if let Some(justification) = self.accounting.derived_reasons.literals(term) {
                if expanded.insert(term) {
                    pending.extend(justification);
                }
                continue;
            }
            if self.tautological_reasons.contains(&term) {
                continue;
            }
            return None;
        }
        Some(out)
    }
}
