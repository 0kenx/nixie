//! Issue #50: what **bounds** on extensionality witnesses decide, eagerly.
//!
//! A set pair's extensionality witness `k` (`~(= a b)` ⇒ `(k ∈ a) ⊕ (k ∈
//! b)`, a fresh integer element) carries the arithmetic layer's atoms on it:
//! `(= k 1)` from `k ∈ {1}`, the trichotomy atoms `(< 1 k)`, `(> 1 k)` – and
//! the same around every other element the witness is told apart from – and,
//! between two witnesses, the arrangement atoms `(< k k')`, `(> k k')` of
//! their own trichotomies. Any **one** of them assigned bounds `k`: a pin
//! `(= k c)` gives `k ∈ [c, c]`, `(< 2 k)` gives `k < 2`, `(not (> 1 k))`
//! gives `k ≥ 1`. Every other atom over witnesses alone then has its value
//! at once – `(= k 1)` is false under `k ≥ 2`; `(> 1 k)` is true under
//! `k = 2`; with `k` and `k'` both pinned, `(< k k')` is decided – and this
//! module propagates it, with the bounding atoms as its reasons. An atom
//! already assigned the other way is a conflict by those atoms alone.
//!
//! Both are tautologies of arithmetic over the atoms cited: the clause
//! `¬B₁ ∨ … ∨ ¬Bₘ ∨ A` for a propagated `A` under bounds `B`, and the empty
//! clause over a crossed pair. Exact over the rationals as well as the
//! integers: a strict bound keeps its infinitesimal, and an atom is forced
//! only when the whole box decides it.
//!
//! # The shape this is for
//!
//! Without this the SAT core committed the witnesses' atoms inconsistently
//! (`(= k 2)` with `(> 2 k)`, two pins, `k ≤ 1` with `k ≥ 2`), and each
//! inconsistency was refuted at the final check only, two literals at a
//! time: the two-step lasso query of
//! `tests/fixtures/tla_lasso_integer_set_elements.smt2` took 4.2 M decisions
//! and 16 k conflicts to answer `sat`, and the checker's 2 000-conflict
//! budget made it `Unknown`.
//!
//! # Scope: the extensionality witnesses only
//!
//! The channel is written for the `set-ext` witnesses and armed for them
//! alone ([`TheoryManager::is_set_extensionality_witness`]). Pins of other
//! terms (the `rel.join` witnesses, the cardinality slacks, the `choose`
//! proxies) are left to the search: propagating their atoms made the honesty
//! net read the candidate model false on the join and `choose` regressions,
//! which is the axiom encodings' business, not a bound's.
//!
//! # Why not the bound-propagation channel
//!
//! [`TheoryManager::derive_arith_bound_propagations`] (the z3
//! `:arith-bound-prop` analogue) derives forced order atoms from the same
//! tracker bounds, but it is armed for QF_UFIDL alone and for a stated
//! reason: its reasons are single-atom consequences only on the
//! difference-logic family, and on denser logics they can be an insufficient
//! subset of the true justification. Armed for set-bearing problems it
//! answered `unknown` on the regressions above. This module propagates from
//! the tracker's single-atom bounds only, cites exactly the atoms that
//! recorded them, and touches nothing else.

use crate::prelude::*;
use crate::solver::types::ArithConstraintType;
use nixie_core::ast::{TermId, TermKind};
use nixie_sat::{Lit, Var};
use nixie_theories::arithmetic::DeltaRational;
use num_rational::Rational64;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use super::TheoryCheckResult;
use super::TheoryManager;

/// One atom over extensionality witnesses alone: `Σ coefᵢ·xᵢ ◖ constant` (an
/// equality is the two one-variable atoms `= c`, kept as one entry).
/// Indexed under each of its terms, so a bound on any of them re-evaluates
/// it.
#[derive(Clone)]
pub(super) enum PinAtom {
    /// `(= x c')`.
    Eq(Var, Rational64),
    /// `Σ coefᵢ·xᵢ ◖ constant`.
    Order(
        Var,
        SmallVec<[(TermId, Rational64); 2]>,
        Rational64,
        ArithConstraintType,
    ),
}

/// A tracker bound: the value (with its infinitesimal for a strict bound)
/// and the atom that recorded it.
type Bound = (DeltaRational, TermId);

/// The bounds of one term: `(lower, upper)`, each `None` when unbounded.
type Box = (Option<Bound>, Option<Bound>);

impl TheoryManager<'_> {
    /// Armed where the QF_UFIDL channel is and for set- and bag-bearing
    /// problems, whose element witnesses are the shape ([`PinAtom`]'s docs).
    pub(crate) fn armed_for_element_witnesses(&self) -> bool {
        self.bound_prop_armed || self.set_element_propagation
    }

    /// Whether `t` is a set pair's **extensionality witness** – the integer
    /// element the set reduction mints for `~(= a b)`
    /// ([`nixie_core::reserved::is_reserved_tag`] with the `set-ext` tag),
    /// the variable the issue-#50 propagations are written for (see the
    /// module docs for why it alone).
    pub(crate) fn is_set_extensionality_witness(&self, t: TermId) -> bool {
        self.manager.get(t).is_some_and(|d| {
            matches!(d.kind, TermKind::Var(name)
                if nixie_core::reserved::is_reserved_tag(self.manager.resolve_str(name), "set-ext"))
        })
    }

    /// The eager step after `x` (an extensionality witness) was bounded – by
    /// a pin or by an order atom over witnesses, `asserted` positive or
    /// negative: the tracker's bounds on the witnesses decide every other
    /// atom over them, and crossed bounds are a conflict.
    ///
    /// `None` when nothing is decided. A bound whose reason names no live
    /// Boolean atom is left alone: the clause builder cannot justify it (it
    /// would answer `None`, and the solver `Unknown`), and the final check
    /// explains such a crossing through the tableau instead.
    pub(crate) fn derive_witness_bound_propagations(
        &mut self,
        x: TermId,
        asserted: Var,
    ) -> Option<TheoryCheckResult> {
        if !self.armed_for_element_witnesses() || !self.is_set_extensionality_witness(x) {
            return None;
        }
        let (lower, upper) = self.theories.arith().prop_bounds_of(x);
        if lower.is_none() && upper.is_none() {
            return None;
        }
        self.build_witness_index();
        let atoms = self.pin_index.as_ref()?.get(&x)?.clone();
        let mut reason: SmallVec<[Lit; 8]> = SmallVec::new();
        for bound in [&lower, &upper].into_iter().flatten() {
            if !self.reason_is_live_atom(bound.1) {
                return None;
            }
            reason.push(self.true_literal_of(bound.1)?);
        }
        // Crossed bounds: the bounding atoms alone refute the assignment.
        if let (Some((lo, a)), Some((hi, b))) = (&lower, &upper)
            && lo > hi
        {
            return Some(self.conflict_from_terms(&[*a, *b]));
        }
        let mut props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        for atom in atoms {
            let (v, holds, atom_reason) = match &atom {
                PinAtom::Eq(v, value) => {
                    let Some(forced) = interval_decides_equality(&lower, &upper, *value) else {
                        continue;
                    };
                    (*v, forced, reason.clone())
                }
                PinAtom::Order(v, terms, constant, kind) => {
                    // Every term's bounds: `x`'s (the trigger) and, for an
                    // arrangement atom between two witnesses, the other's –
                    // each a single atom's consequence, so the clause stays
                    // justified by the atoms alone. A term with no bound
                    // leaves its side infinite, and an infinite side decides
                    // only what the other sides do.
                    let mut bounds: Vec<Box> = Vec::with_capacity(terms.len());
                    let mut atom_reason: SmallVec<[Lit; 8]> = SmallVec::new();
                    for (term, _) in terms.iter() {
                        if *term == x {
                            bounds.push((lower.clone(), upper.clone()));
                            continue;
                        }
                        let (lo, hi) = self.theories.arith().prop_bounds_of(*term);
                        let mut cited = true;
                        for bound in [&lo, &hi].into_iter().flatten() {
                            match (
                                self.reason_is_live_atom(bound.1),
                                self.true_literal_of(bound.1),
                            ) {
                                (true, Some(l)) => {
                                    if !atom_reason.contains(&l) {
                                        atom_reason.push(l);
                                    }
                                }
                                _ => cited = false,
                            }
                        }
                        if !cited {
                            // Not justifiable: treat the term as unbounded.
                            atom_reason.clear();
                            bounds.push((None, None));
                            continue;
                        }
                        bounds.push((lo, hi));
                    }
                    let Some(forced) = interval_decides_order(&bounds, terms, *constant, *kind)
                    else {
                        continue;
                    };
                    let mut r = reason.clone();
                    for l in atom_reason {
                        if !r.contains(&l) {
                            r.push(l);
                        }
                    }
                    (*v, forced, r)
                }
            };
            if v == asserted {
                continue;
            }
            // Liveness is the level map (`is_level_assigned`): the polarity
            // stamp outlives a backtrack ("was set at some point"), and an
            // atom the core has unassigned is free to propagate again –
            // reading the stamp as liveness built a conflict clause with an
            // unassigned literal in it (the conflict-clause builder's
            // debug net caught it).
            if self.is_level_assigned(v) {
                if self.assigned_pol_of(v) == Some(!holds) {
                    // The bounds and the atom disagree: refuted where the
                    // atom was asserted, by the atoms alone.
                    let mut terms: Vec<TermId> = Vec::new();
                    for bound in [&lower, &upper].into_iter().flatten() {
                        terms.push(bound.1);
                    }
                    terms.push(self.term_for_var(v));
                    return Some(self.conflict_from_terms(&terms));
                }
                continue;
            }
            props.push((if holds { Lit::pos(v) } else { Lit::neg(v) }, atom_reason));
        }
        (!props.is_empty()).then_some(TheoryCheckResult::Propagated(props))
    }

    /// Whether `term` is a live Boolean atom the clause builder can blame.
    fn reason_is_live_atom(&self, term: TermId) -> bool {
        self.term_to_var.contains_key(&term) && self.reason_literal_is_live(term)
    }

    /// The literal of `term`'s atom that is **true** under the current
    /// assignment (the reason of a propagation must be true).
    fn true_literal_of(&self, term: TermId) -> Option<Lit> {
        let var = *self.term_to_var.get(&term)?;
        match self.assigned_pol_of(var) {
            Some(true) => Some(Lit::pos(var)),
            Some(false) => Some(Lit::neg(var)),
            None => None,
        }
    }

    /// Build the index of atoms over witnesses, by term, once per manager
    /// (the atom maps it borrows do not change under it; atoms minted
    /// mid-search rebuild the manager).
    fn build_witness_index(&mut self) {
        if self.pin_index.is_some() {
            return;
        }
        let mut index: FxHashMap<TermId, SmallVec<[PinAtom; 4]>> = FxHashMap::default();
        for (&v, constraint) in self.var_to_constraint.iter() {
            let super::Constraint::Eq(a, b) = constraint else {
                continue;
            };
            match (
                super::genuine_fixed_var(*a, *b, self.manager)
                    .filter(|_| self.is_set_extensionality_witness(*a)),
                super::genuine_fixed_var(*b, *a, self.manager)
                    .filter(|_| self.is_set_extensionality_witness(*b)),
            ) {
                (Some(value), _) => index.entry(*a).or_default().push(PinAtom::Eq(v, value)),
                (None, Some(value)) => index.entry(*b).or_default().push(PinAtom::Eq(v, value)),
                (None, None) => {}
            }
        }
        for (&v, parsed) in self.var_to_parsed_arith.iter() {
            if parsed.eq_placeholder {
                continue;
            }
            let terms: SmallVec<[(TermId, Rational64); 2]> = parsed
                .terms
                .iter()
                .filter(|(_, k)| !k.is_zero())
                .copied()
                .collect();
            if terms.is_empty()
                || terms
                    .iter()
                    .any(|(t, _)| !self.is_set_extensionality_witness(*t))
            {
                continue;
            }
            for (term, _) in &terms {
                index.entry(*term).or_default().push(PinAtom::Order(
                    v,
                    terms.clone(),
                    parsed.constant,
                    parsed.constraint_type,
                ));
            }
        }
        self.pin_index = Some(index);
    }
}

/// Scale a bound by a nonzero coefficient, keeping the strictness sign right
/// (a negative coefficient turns a lower bound into an upper one).
fn scale(bound: &Bound, coef: Rational64) -> Bound {
    (
        DeltaRational::new(bound.0.real * coef, bound.0.delta * coef),
        bound.1,
    )
}

/// Add two bounds: values and strictness both add (a reason is not kept –
/// the caller cites every bound it used).
fn add(a: &DeltaRational, b: &DeltaRational) -> DeltaRational {
    *a + *b
}

/// The range `Σ coefᵢ·xᵢ` takes over the box, as `(min, max)` of values; an
/// infinite side is `None`.
fn range(
    bounds: &[Box],
    terms: &[(TermId, Rational64)],
) -> (Option<DeltaRational>, Option<DeltaRational>) {
    let mut min: Option<DeltaRational> = Some(DeltaRational::from_rational(Rational64::zero()));
    let mut max: Option<DeltaRational> = Some(DeltaRational::from_rational(Rational64::zero()));
    for ((lo, hi), (_, coef)) in bounds.iter().zip(terms) {
        let (small, large) = if coef.is_positive() {
            (lo, hi)
        } else {
            (hi, lo)
        };
        min = match (min, small) {
            (Some(m), Some(s)) => Some(add(&m, &scale(s, *coef).0)),
            _ => None,
        };
        max = match (max, large) {
            (Some(m), Some(l)) => Some(add(&m, &scale(l, *coef).0)),
            _ => None,
        };
    }
    (min, max)
}

/// Whether `x ∈ [lower, upper]` forces `(= x c)` – `Some(true)` only for a
/// pin at `c`, `Some(false)` when `c` is outside the interval, `None` when
/// the interval does not decide it.
fn interval_decides_equality(
    lower: &Option<Bound>,
    upper: &Option<Bound>,
    c: Rational64,
) -> Option<bool> {
    let c = DeltaRational::from_rational(c);
    let below = lower.as_ref().is_some_and(|(lo, _)| *lo > c);
    let above = upper.as_ref().is_some_and(|(hi, _)| *hi < c);
    if below || above {
        return Some(false);
    }
    let pinned = lower.as_ref().is_some_and(|(lo, _)| *lo == c)
        && upper.as_ref().is_some_and(|(hi, _)| *hi == c);
    pinned.then_some(true)
}

/// Whether `Σ coefᵢ·xᵢ ◖ constant` is forced over the box, and which way;
/// `None` when the box does not decide it. The atom holds on the whole box
/// when its far edge does, and fails on the whole box when its near edge
/// refutes it.
fn interval_decides_order(
    bounds: &[Box],
    terms: &[(TermId, Rational64)],
    constant: Rational64,
    kind: ArithConstraintType,
) -> Option<bool> {
    let (min, max) = range(bounds, terms);
    let edge = DeltaRational::from_rational(constant);
    let inclusive = matches!(kind, ArithConstraintType::Le | ArithConstraintType::Ge);
    let upper_edge = matches!(kind, ArithConstraintType::Le | ArithConstraintType::Lt);
    use core::cmp::Ordering;
    // `m` satisfies the comparison against the edge.
    let satisfies = |m: &DeltaRational| match m.cmp(&edge) {
        Ordering::Less => upper_edge,
        Ordering::Greater => !upper_edge,
        Ordering::Equal => inclusive,
    };
    // The comparison refuted by `m`: past the edge, or on it when exclusive.
    let refutes = |m: &DeltaRational| match m.cmp(&edge) {
        Ordering::Less => !upper_edge,
        Ordering::Greater => upper_edge,
        Ordering::Equal => !inclusive,
    };
    let far = if upper_edge {
        max.as_ref()
    } else {
        min.as_ref()
    };
    let near = if upper_edge {
        min.as_ref()
    } else {
        max.as_ref()
    };
    if far.is_some_and(satisfies) {
        Some(true)
    } else if near.is_some_and(refutes) {
        Some(false)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(real: i64, delta: i64) -> Bound {
        (
            DeltaRational::new(
                Rational64::from_integer(real),
                Rational64::from_integer(delta),
            ),
            TermId::new(0),
        )
    }

    /// A pin decides every one-variable atom on it; a strict bound keeps its
    /// infinitesimal (`k < 2` does not make `k ≤ 1` true over the rationals,
    /// nor `(= k 1)`).
    #[test]
    fn intervals_decide_what_the_arithmetic_decides() {
        let k = Rational64::from_integer;
        let pin: Box = (Some(b(2, 0)), Some(b(2, 0)));
        let t = TermId::new(1);
        let one = [(t, k(1))];
        assert_eq!(
            interval_decides_order(&[pin.clone()], &one, k(2), ArithConstraintType::Le),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(&[pin.clone()], &one, k(2), ArithConstraintType::Lt),
            Some(false)
        );
        assert_eq!(
            interval_decides_order(&[pin.clone()], &one, k(1), ArithConstraintType::Gt),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(&[pin.clone()], &one, k(3), ArithConstraintType::Ge),
            Some(false)
        );
        assert_eq!(interval_decides_equality(&pin.0, &pin.1, k(2)), Some(true));
        assert_eq!(interval_decides_equality(&pin.0, &pin.1, k(1)), Some(false));
        // `k < 2`: `k > 1` is undecided (rationals), `k ≥ 2` is false.
        let below: Box = (None, Some(b(2, -1)));
        assert_eq!(
            interval_decides_order(&[below.clone()], &one, k(1), ArithConstraintType::Gt),
            None
        );
        assert_eq!(
            interval_decides_order(&[below.clone()], &one, k(2), ArithConstraintType::Ge),
            Some(false)
        );
        assert_eq!(
            interval_decides_equality(&below.0, &below.1, k(2)),
            Some(false)
        );
        assert_eq!(interval_decides_equality(&below.0, &below.1, k(1)), None);
        // Two pinned witnesses: their arrangement atom is decided, with the
        // coefficient's sign handled (`k − k' < 0`).
        let pin1: Box = (Some(b(2, 0)), Some(b(2, 0)));
        let pin2: Box = (Some(b(5, 0)), Some(b(5, 0)));
        let two = [(t, k(1)), (TermId::new(2), k(-1))];
        assert_eq!(
            interval_decides_order(
                &[pin1.clone(), pin2.clone()],
                &two,
                k(0),
                ArithConstraintType::Lt
            ),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(
                &[pin2.clone(), pin1.clone()],
                &two,
                k(0),
                ArithConstraintType::Lt
            ),
            Some(false)
        );
        // One of them unbounded: undecided.
        assert_eq!(
            interval_decides_order(&[pin1, (None, None)], &two, k(0), ArithConstraintType::Lt),
            None
        );
    }
}
