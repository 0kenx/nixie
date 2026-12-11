//! What **bounds** on a term decide, eagerly: a flattened equality-`ite`
//! table's result decides its rows (issue #120), and the extensionality
//! witnesses decide their order atoms (issue #50).
//!
//! # The table's result
//!
//! An equality-`ite` lookup table read at a constant was refuted one row at
//! a time, each row after a full re-descent of the vocabulary.  The table
//! `(ite (= q k₁) v₁ (ite (= q k₂) v₂ … d))` is flattened
//! (`Solver::flatten_eq_ite_tables`) to one result `r` with the rows
//! `(= q kᵢ) ⇒ (= r vᵢ)` and the default `(∧ᵢ (≠ q kᵢ)) ⇒ (= r d)`, and the
//! read `(not (>= r 0))` bounds `r`: a bound on `r` that excludes a row's
//! value refutes that row's equality – `r < 0` with every `vᵢ ≥ 0` refutes
//! all of them, and the default's – and nothing propagated it.  The
//! arithmetic solver had the bound the moment its atom was asserted (a
//! one-variable atom `x ◖ c` bounds `x` at once); the equality atoms over
//! `r` were never read against it, so the SAT core decided the rows one by
//! one, the final check refuted each, and a unit was learned per row: 50 k
//! decisions at 40 rows, 158 k at 80, 818 k at 160, where z3 decides
//! nothing – and the publication certificate's 100 000-decision budget
//! turned that into `unknown` for the quantified points of #82 at n ≥ 80.
//!
//! So the `(= r v)` atoms of a table's result are indexed under `r`, and a
//! bound on `r` – a pin, a one-variable order atom, either polarity –
//! decides them: `v` outside `[lower, upper]` is a propagated `¬(= r v)`
//! with the bounding atoms as its reason, and `r` pinned at `v` is a
//! propagated `(= r v)`. Two-sided by construction (an equality is the
//! conjunction of its two one-sided readings, so it is refuted when either
//! is), exact over the rationals as well as the integers (a strict bound
//! keeps its infinitesimal), and a tautology over the cited atoms: the
//! clause `¬B₁ ∨ … ∨ ¬Bₘ ∨ A` for a propagated `A` under bounds `B`.  The
//! table above is refuted at the root: `r < 0` gives `¬(= r vᵢ)` for every
//! row, the rows' clauses give `¬(= q kᵢ)`, and the default's clause is
//! false – no decision.
//!
//! # The witnesses' order atoms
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
//! already assigned the other way is a conflict by those atoms alone, and
//! so is a crossed pair of bounds on a witness.
//!
//! Without this the SAT core committed the witnesses' atoms inconsistently
//! (`(= k 2)` with `(> 2 k)`, two pins, `k ≤ 1` with `k ≥ 2`), and each
//! inconsistency was refuted at the final check only, two literals at a
//! time: the two-step lasso query of
//! `tests/fixtures/tla_lasso_integer_set_elements.smt2` took 4.2 M decisions
//! and 16 k conflicts to answer `sat`, and the checker's 2 000-conflict
//! budget made it `Unknown`.
//!
//! # Scope: every other term's atoms are the search's
//!
//! The equality propagation was measured over every numeric term and is
//! confined to the table's result for two recorded reasons.  On QF_UFIDL
//! each propagated `¬(= x c)` activates the atom's trichotomy clause, the
//! strict atoms decided from it enter the tableau, and every entry re-runs
//! the Dutertre channel below: `vlsat3_f30` at a fixed 3 000-conflict
//! budget cost 4.6× the instructions.  And the set reductions admit
//! candidates their model synthesis declines (the cardinality is blind to a
//! join's splits), so the search's reach of a publishable model is fragile
//! – with the propagation over the join middles' and the tuples' selectors'
//! atoms, `a_join_over_a_singleton_operand_keeps_its_witness` answered
//! `unknown` where the unprompted search had not.  Those are the axiom
//! encodings' business, not a bound's.  The order-atom channel is written
//! for the `set-ext` witnesses and armed for them alone
//! ([`TheoryManager::is_set_extensionality_witness`]).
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

/// One atom a bound on one of its terms decides: `(= x c)` for a flattened
/// table's result (and an extensionality witness), kept as one entry; and,
/// for an extensionality witness, an order atom `Σ coefᵢ·xᵢ ◖ constant`
/// over witnesses alone.  Indexed under each of its terms, so a bound on
/// any of them re-evaluates it.
#[derive(Clone)]
pub(super) enum PinAtom {
    /// `(= x c)`.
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
    /// the variable the issue-#50 order-atom propagations are written for
    /// (see the module docs for why it alone).
    pub(crate) fn is_set_extensionality_witness(&self, t: TermId) -> bool {
        self.manager.get(t).is_some_and(|d| {
            matches!(d.kind, TermKind::Var(name)
                if nixie_core::reserved::is_reserved_tag(self.manager.resolve_str(name), "set-ext"))
        })
    }

    /// The eager step after `x` was bounded – by a pin or by a one-variable
    /// order atom over `x`, `asserted` positive or negative: the tracker's
    /// bounds on `x` decide `x`'s `(= x c)` atoms (a table's result; a
    /// witness), a witness's order atoms over `x`, and crossed bounds on a
    /// witness.
    ///
    /// `None` when nothing is decided. A bound whose reason names no live
    /// Boolean atom is left alone: the clause builder cannot justify it (it
    /// would answer `None`, and the solver `Unknown`), and the final check
    /// explains such a crossing through the tableau instead.
    pub(crate) fn derive_bound_propagations(
        &mut self,
        x: TermId,
        asserted: Var,
    ) -> Option<TheoryCheckResult> {
        let (lower, upper) = self.theories.arith().prop_bounds_of(x);
        if lower.is_none() && upper.is_none() {
            return None;
        }
        self.build_pin_index();
        let atoms = self.pin_index.as_ref()?.get(&x)?.clone();
        // A pin records both bounds under its own atom: cite it once.
        let mut reason: SmallVec<[Lit; 8]> = SmallVec::new();
        for bound in [&lower, &upper].into_iter().flatten() {
            if !self.reason_is_live_atom(bound.1) {
                return None;
            }
            let lit = self.true_literal_of(bound.1)?;
            if !reason.contains(&lit) {
                reason.push(lit);
            }
        }
        // The order atoms are a witness's alone, and so is the crossed-pair
        // conflict (elsewhere the simplex's own crossed-bound probe runs
        // right after the assertion).
        let witness = self.armed_for_element_witnesses() && self.is_set_extensionality_witness(x);
        if witness
            && let (Some((lo, a)), Some((hi, b))) = (&lower, &upper)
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
                PinAtom::Order(..) if !witness => continue,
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
                            bounds.push((lower, upper));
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
                    // atom was asserted, by every atom the decision rests
                    // on – `x`'s bounds and, for an arrangement atom between
                    // two witnesses, the other witness's, exactly the
                    // reason the propagation below carries. Citing `x`'s
                    // bounds alone wrote a clause the theory does not
                    // entail: `w ≥ 1` refutes `(< w w')` only together
                    // with `w'`'s bound, and the clause learned without it,
                    // `(> 1 w) ∨ ¬(< w w')`, was one of a storm of such that
                    // ended in a false `unsat` (`FunExcept1.tla` under the
                    // relevancy arm, 2026-12-11).
                    let mut lits: SmallVec<[Lit; 8]> =
                        atom_reason.iter().map(|l| l.negate()).collect();
                    lits.push(if holds { Lit::pos(v) } else { Lit::neg(v) });
                    return Some(TheoryCheckResult::Conflict(lits));
                }
                continue;
            }
            props.push((if holds { Lit::pos(v) } else { Lit::neg(v) }, atom_reason));
        }
        (!props.is_empty()).then_some(TheoryCheckResult::Propagated(props))
    }

    /// Whether `t` is the result of a flattened equality-`ite` table – the
    /// fresh variable `Solver::flatten_eq_ite_tables` (`solver/ite_table.rs`)
    /// reads a lookup spine through, named with the `ite-table` tag
    /// ([`nixie_core::reserved::is_reserved_tag`]) – the term whose `(= r v)`
    /// atoms the equality propagation decides (see the module docs).
    fn is_ite_table_result(&self, t: TermId) -> bool {
        self.manager.get(t).is_some_and(|d| {
            matches!(d.kind, TermKind::Var(name)
                if nixie_core::reserved::is_reserved_tag(self.manager.resolve_str(name), "ite-table"))
        })
    }

    /// Whether the `(= x c)` atoms over `x` are the equality propagation's:
    /// a flattened table's result, always; an extensionality witness's where
    /// its order atoms are armed ([`Self::armed_for_element_witnesses`]);
    /// every other term's are the search's alone (see the module docs).
    fn propagates_equality_atoms_of(&self, x: TermId) -> bool {
        if self.is_ite_table_result(x) {
            return true;
        }
        self.is_set_extensionality_witness(x) && self.armed_for_element_witnesses()
    }

    /// Whether `term` is a live Boolean atom the clause builder can blame.
    fn reason_is_live_atom(&self, term: TermId) -> bool {
        self.tables.term_to_var.contains_key(&term) && self.reason_literal_is_live(term)
    }

    /// The literal of `term`'s atom that is **true** under the current
    /// assignment (the reason of a propagation must be true).
    fn true_literal_of(&self, term: TermId) -> Option<Lit> {
        let var = *self.tables.term_to_var.get(&term)?;
        match self.assigned_pol_of(var) {
            Some(true) => Some(Lit::pos(var)),
            Some(false) => Some(Lit::neg(var)),
            None => None,
        }
    }

    /// Build the index of atoms by term, once per manager (the atom maps it
    /// borrows do not change under it; atoms minted mid-search rebuild the
    /// manager): the `(= x c)` atoms the equality propagation decides under
    /// their `x`, and a witness's order atoms under each of their terms.
    fn build_pin_index(&mut self) {
        if self.pin_index.is_some() {
            return;
        }
        let mut index: FxHashMap<TermId, SmallVec<[PinAtom; 4]>> = FxHashMap::default();
        for (&v, constraint) in self.tables.var_to_constraint.iter() {
            let super::Constraint::Eq(a, b) = constraint else {
                continue;
            };
            match (
                super::genuine_fixed_var(*a, *b, self.manager)
                    .filter(|_| self.propagates_equality_atoms_of(*a)),
                super::genuine_fixed_var(*b, *a, self.manager)
                    .filter(|_| self.propagates_equality_atoms_of(*b)),
            ) {
                (Some(value), _) => index.entry(*a).or_default().push(PinAtom::Eq(v, value)),
                (None, Some(value)) => index.entry(*b).or_default().push(PinAtom::Eq(v, value)),
                (None, None) => {}
            }
        }
        for (&v, parsed) in self.tables.var_to_parsed_arith.iter() {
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
            interval_decides_order(&[pin], &one, k(2), ArithConstraintType::Le),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(&[pin], &one, k(2), ArithConstraintType::Lt),
            Some(false)
        );
        assert_eq!(
            interval_decides_order(&[pin], &one, k(1), ArithConstraintType::Gt),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(&[pin], &one, k(3), ArithConstraintType::Ge),
            Some(false)
        );
        assert_eq!(interval_decides_equality(&pin.0, &pin.1, k(2)), Some(true));
        assert_eq!(interval_decides_equality(&pin.0, &pin.1, k(1)), Some(false));
        // `k < 2`: `k > 1` is undecided (rationals), `k ≥ 2` is false.
        let below: Box = (None, Some(b(2, -1)));
        assert_eq!(
            interval_decides_order(&[below], &one, k(1), ArithConstraintType::Gt),
            None
        );
        assert_eq!(
            interval_decides_order(&[below], &one, k(2), ArithConstraintType::Ge),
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
            interval_decides_order(&[pin1, pin2], &two, k(0), ArithConstraintType::Lt),
            Some(true)
        );
        assert_eq!(
            interval_decides_order(&[pin2, pin1], &two, k(0), ArithConstraintType::Lt),
            Some(false)
        );
        // One of them unbounded: undecided.
        assert_eq!(
            interval_decides_order(&[pin1, (None, None)], &two, k(0), ArithConstraintType::Lt),
            None
        );
    }

    /// The two-sided reading of an equality atom: a bound on either side that
    /// excludes the numeral refutes it, on the strict side too (`r < 0`
    /// refutes `(= r 0)`, and every `(= r i)` with `i > 0`), and an interval
    /// that contains the numeral without pinning it decides nothing.
    #[test]
    fn an_equality_to_a_numeral_is_decided_two_sided() {
        let k = Rational64::from_integer;
        // `r < 0`: upper `0 − δ`, no lower.
        let negative: Box = (None, Some(b(0, -1)));
        assert_eq!(
            interval_decides_equality(&negative.0, &negative.1, k(0)),
            Some(false)
        );
        assert_eq!(
            interval_decides_equality(&negative.0, &negative.1, k(79)),
            Some(false)
        );
        assert_eq!(
            interval_decides_equality(&negative.0, &negative.1, k(-1)),
            None
        );
        // `r > 5`: lower `5 + δ`.
        let above: Box = (Some(b(5, 1)), None);
        assert_eq!(
            interval_decides_equality(&above.0, &above.1, k(5)),
            Some(false)
        );
        assert_eq!(
            interval_decides_equality(&above.0, &above.1, k(4)),
            Some(false)
        );
        assert_eq!(interval_decides_equality(&above.0, &above.1, k(6)), None);
        // `3 ≤ r ≤ 7`: `(= r 5)` and `(= r 7)` undecided, `(= r 2)` and
        // `(= r 8)` refuted.
        let span: Box = (Some(b(3, 0)), Some(b(7, 0)));
        assert_eq!(interval_decides_equality(&span.0, &span.1, k(5)), None);
        assert_eq!(interval_decides_equality(&span.0, &span.1, k(7)), None);
        assert_eq!(
            interval_decides_equality(&span.0, &span.1, k(2)),
            Some(false)
        );
        assert_eq!(
            interval_decides_equality(&span.0, &span.1, k(8)),
            Some(false)
        );
    }
}
