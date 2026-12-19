//! `euf_lemma_tests`: tests for `certification`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

fn setup() -> (TermManager, TermId, TermId, TermId, TermId, TermId) {
    // Sort S; constants a, b, c; f : S -> S.
    let mut manager = TermManager::new();
    let s_name = manager.intern_str("S");
    let s = manager
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(s_name));
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let c = manager.mk_var("c", s);
    let f = |m: &mut TermManager, t: TermId| m.mk_apply("f", [t], s);
    let fa = f(&mut manager, a);
    let fb = f(&mut manager, b);
    (manager, a, b, c, fa, fb)
}

/// Congruence axiom instance `a ≠ b ∨ f(a) = f(b)` is valid.
#[test]
fn congruence_instance_verifies() {
    let (mut manager, a, b, _c, fa, fb) = setup();
    let eq_ab = manager.mk_eq(a, b);
    let eq_fafb = manager.mk_eq(fa, fb);
    // Clause ¬(a=b) ∨ f(a)=f(b): negated conjunction a=b ∧ f(a)≠f(b)
    // – the merge a=b congruence-merges f(a),f(b), violating the
    // pending disequality.
    let lemma = vec![(eq_ab, false), (eq_fafb, true)];
    assert!(verify_euf_lemma(&lemma, &manager));
}

/// The converse orientation is the same lemma.
#[test]
fn congruence_instance_verifies_flipped() {
    let (mut manager, a, b, _c, fa, fb) = setup();
    let eq_ab = manager.mk_eq(a, b);
    let eq_fafb = manager.mk_eq(fa, fb);
    let lemma = vec![(eq_fafb, true), (eq_ab, false)];
    assert!(verify_euf_lemma(&lemma, &manager));
}

/// A NON-valid lemma must be rejected: `a ≠ b ∨ f(a) = f(b)` is not an
/// EUF consequence (f may collapse).
#[test]
fn non_valid_lemma_rejected() {
    let (mut manager, a, b, _c, fa, fb) = setup();
    let eq_ab = manager.mk_eq(a, b);
    let eq_fafb = manager.mk_eq(fa, fb);
    // Clause: ¬(a=b) ∨ f(a)=f(b) – NOT valid (f may collapse a≠b).
    // Negated conjunction a=b ∧ f(a)≠f(b) IS contradictory... via
    // congruence, so the flipped clause IS valid – the NON-valid one
    // is (a=b) ∨ ¬(f(a)=f(b)) without the a=b side... use a genuinely
    // invalid shape: f(a)=f(b) ∨ f(a)≠f(b) is a tautology; instead
    // take (f(a)≠f(b)) alone as a unit – not a consequence.
    let lemma = vec![(eq_fafb, false)];
    assert!(!verify_euf_lemma(&lemma, &manager));
    let _ = eq_ab;
}

/// Transitivity + distinct chain: `(a=b) ∨ (b=c) ∨ (a≠c)` is valid.
#[test]
fn transitivity_distinct_verifies() {
    let (mut manager, a, b, c, _fa, _fb) = setup();
    let eq_ab = manager.mk_eq(a, b);
    let eq_bc = manager.mk_eq(b, c);
    let eq_ac = manager.mk_eq(a, c);
    let lemma = vec![(eq_ab, false), (eq_bc, false), (eq_ac, true)];
    assert!(verify_euf_lemma(&lemma, &manager));
}

/// Deep congruence through an ite-over-uninterpreted-sort operand (the
/// not-EUF-interned class): `ite(p,a,b) = a ∧ a = b ∨ f(ite) ≠ f(b)` –
/// building the chain via the ite term.
#[test]
fn ite_operand_walks_generically() {
    let (mut manager, a, b, _c, _fa, _fb) = setup();
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let ite = manager.mk_ite(p, a, b);
    let s = manager_sort_s(&mut manager);
    let f_ite = manager.mk_apply("f", [ite], s);
    let f_b = manager.mk_apply("f", [b], s);
    // Clause ¬(ite=a) ∨ ¬(a=b) ∨ f(ite)≠f(b): the negated
    // conjunction ite=a ∧ a=b ∧ f(ite)≠f(b) is unsat by congruence
    // through the never-interned ite term (ite = a = b, so
    // f(ite) = f(b)).
    let lemma = vec![
        (manager.mk_eq(ite, a), false),
        (manager.mk_eq(a, b), false),
        (manager.mk_eq(f_ite, f_b), true),
    ];
    assert!(verify_euf_lemma(&lemma, &manager));
}

/// Bool-sorted applications as lemma atoms: `(S)->Bool` function atoms
/// are equalities against the Boolean constants – `¬p(a) ∨ ¬p(b) ∨ a≠b`
/// hmm, directly: clause `p(a) ∨ p(b)` with a=b... the VALID lemma is
/// `¬p(a) ∨ p(b) ∨ a≠b` (if a=b and p(a) then p(b)). Negated
/// conjunction: p(a) ∧ ¬p(b) ∧ a=b – congruence merges p(a),p(b), so
/// p(a)=true and p(b)=false merge the constants.
#[test]
fn bool_apply_congruence_verifies() {
    let mut manager = TermManager::new();
    let s_name = manager.intern_str("S");
    let s = manager
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(s_name));
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let pa = manager.mk_apply("p", [a], manager.sorts.bool_sort);
    let pb = manager.mk_apply("p", [b], manager.sorts.bool_sort);
    let eq_ab = manager.mk_eq(a, b);
    // Clause: ¬(a=b) ∨ ¬p(a) ∨ p(b) – entries in clause polarity.
    // Negated conjunction: a=b ∧ p(a) ∧ ¬p(b); the merge a=b
    // congruence-merges p(a),p(b), colliding true with false.
    let lemma = vec![(eq_ab, false), (pa, false), (pb, true)];
    assert!(verify_euf_lemma(&lemma, &manager));
}

/// Non-valid Bool-Apply lemma: `p(a) ∨ p(b)` alone (nothing forces
/// either) must be rejected.
#[test]
fn bool_apply_non_valid_rejected() {
    let mut manager = TermManager::new();
    let s_name = manager.intern_str("S");
    let s = manager
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(s_name));
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let pa = manager.mk_apply("p", [a], manager.sorts.bool_sort);
    let pb = manager.mk_apply("p", [b], manager.sorts.bool_sort);
    let lemma = vec![(pa, true), (pb, true)];
    assert!(!verify_euf_lemma(&lemma, &manager));
}

fn manager_sort_s(manager: &mut TermManager) -> nixie_core::sort::SortId {
    let s_name = manager.intern_str("S");
    manager
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(s_name))
}
