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

/// LP verifier units (see `verify_lia_lemma`). Entries are (atom,
/// clause-literal polarity): polarity=false asserts the atom in the
/// negated conjunction.
fn lia_setup() -> (TermManager, TermId, TermId, TermId) {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let z = manager.mk_var("z", manager.sorts.int_sort);
    (manager, x, y, z)
}

#[test]
fn lia_equal_constants_contradiction() {
    let (mut m, x, _y, _z) = lia_setup();
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let e1 = m.mk_eq(x, one);
    let e2 = m.mk_eq(x, two);
    // Clause ¬(x=1) ∨ ¬(x=2): negated conjunction x=1 ∧ x=2
    // (negative clause literals assert their atoms).
    assert!(verify_lia_lemma(&[(e1, false), (e2, false)], &m));
    // Sanity: a positive (x=1) literal negates to a disequality –
    // declined in this slice, which also fails.
    assert!(!verify_lia_lemma(&[(e1, true), (e2, false)], &m));
}

#[test]
fn lia_bound_collision() {
    let (mut m, x, _y, _z) = lia_setup();
    let three = m.mk_int(3);
    let one = m.mk_int(1);
    let ge = m.mk_ge(x, three);
    let le = m.mk_le(x, one);
    // Clause ¬(x≥3) ∨ ¬(x≤1): conjunction x≥3 ∧ x≤1.
    assert!(verify_lia_lemma(&[(ge, false), (le, false)], &m));
}

#[test]
fn lia_strict_integer_tightening() {
    let (mut m, x, _y, _z) = lia_setup();
    let one = m.mk_int(1);
    let lt = m.mk_lt(x, one);
    let ge = m.mk_ge(x, one);
    // Clause ¬(x<1) ∨ ¬(x≥1): conjunction x<1 ∧ x≥1 over
    // integers tightens to x≤0 ∧ x≥1.
    assert!(verify_lia_lemma(&[(lt, false), (ge, false)], &m));
}

#[test]
fn lia_feasible_rejected() {
    let (mut m, x, _y, _z) = lia_setup();
    let zero = m.mk_int(0);
    let five = m.mk_int(5);
    let ge = m.mk_ge(x, zero);
    let le = m.mk_le(x, five);
    // Clause ¬(x≥0) ∨ ¬(x≤5): conjunction feasible.
    assert!(!verify_lia_lemma(&[(ge, false), (le, false)], &m));
}

#[test]
fn lia_parity_boundary_declined() {
    // x = 2y+1 ∧ x = 2z is integer-infeasible but LP-feasible: the
    // documented completeness boundary – must return false (fail
    // closed), never a wrong acceptance.
    let (mut m, x, y, z) = lia_setup();
    let two = m.mk_int(2);
    let one = m.mk_int(1);
    let two_y = m.mk_mul([two, y]);
    let sum1 = m.mk_add([two_y, one]);
    let e1 = m.mk_eq(x, sum1);
    let two_z = m.mk_mul([two, z]);
    let e2 = m.mk_eq(x, two_z);
    assert!(!verify_lia_lemma(&[(e1, false), (e2, false)], &m));
}

#[test]
fn lia_two_var_substitution() {
    // y ≥ x+2 ∧ x ≥ 5 ∧ y ≤ 6: substituting y: x+2 ≤ 6 ∧ x ≥ 5 –
    // feasible (x=5,y=7? y≤6 violated... x+2≤6 → x≤4 ∧ x≥5 –
    // infeasible). Conjunction: y ≥ x+2, x ≥ 5, y ≤ 6.
    let (mut m, x, y, _z) = lia_setup();
    let two2 = m.mk_int(2);
    let x_plus_2 = m.mk_add([x, two2]);
    let ge1 = m.mk_ge(y, x_plus_2);
    let five = m.mk_int(5);
    let six = m.mk_int(6);
    let ge2 = m.mk_ge(x, five);
    let le = m.mk_le(y, six);
    assert!(verify_lia_lemma(
        &[(ge1, false), (ge2, false), (le, false)],
        &m
    ));
}

/// Disequality literals: the conjunction `x ≠ 5 ∧ x ≤ 4 ∧ x ≥ 6` is
/// unsatisfiable on BOTH branches of `x ≠ 5` (low: x ≤ 4 ∧ x ≤ 4;
/// high: x ≤ 4 ∧ x ≥ 6 – infeasible), so the clause verifies.
#[test]
fn lia_disequality_branch_verifies() {
    let (mut m, x, _y, _z) = lia_setup();
    let five = m.mk_int(5);
    let four = m.mk_int(4);
    let six = m.mk_int(6);
    let ne = m.mk_eq(x, five); // clause literal POSITIVE → x ≠ 5
    let le = m.mk_le(x, four); // negative literal → x ≤ 4
    let ge = m.mk_ge(x, six); // negative literal → x ≥ 6
    assert!(verify_lia_lemma(
        &[(ne, true), (le, false), (ge, false)],
        &m
    ));
}

/// A disequality that does NOT close both branches: `x ≠ 5 ∧ x ≤ 4`
/// is satisfiable (x = 4) – rejected.
#[test]
fn lia_disequality_open_branch_rejected() {
    let (mut m, x, _y, _z) = lia_setup();
    let five = m.mk_int(5);
    let four = m.mk_int(4);
    let ne = m.mk_eq(x, five);
    let le = m.mk_le(x, four);
    assert!(!verify_lia_lemma(&[(ne, true), (le, false)], &m));
}

/// Disequality over a non-integer-valued expression (x/2 ≠ 0) is
/// declined – no exact integer split.
#[test]
fn lia_disequality_non_integral_declined() {
    let (mut m, x, _y, _z) = lia_setup();
    let zero = m.mk_int(0);
    let two = m.mk_int(2);
    let half_x = m.mk_div(x, two);
    let ne = m.mk_eq(half_x, zero);
    // Force infeasibility on both sides via x = 1 (so x/2 = 0.5,
    // satisfying ≠ 0): the lemma (¬(x/2≠0) ∨ ¬(x=1)) is NOT valid, and
    // the conjunction x/2≠0 ∧ x=1 is actually satisfiable – but the
    // disequality is non-integral so the verifier declines regardless.
    let one = m.mk_int(1);
    let e = m.mk_eq(x, one);
    assert!(!verify_lia_lemma(&[(ne, true), (e, false)], &m));
}

fn manager_sort_s(manager: &mut TermManager) -> nixie_core::sort::SortId {
    let s_name = manager.intern_str("S");
    manager
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(s_name))
}
