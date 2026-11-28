//! `tests`: tests for `simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_rational::BigRational;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

#[test]
fn test_simplify_polynomial_zero() {
    let zero = Polynomial::zero();
    let simplified = simplify_polynomial(&zero);
    assert!(simplified.is_zero());
}

#[test]
fn test_simplify_polynomial_constant() {
    let c = Polynomial::constant(rat(5));
    let simplified = simplify_polynomial(&c);
    assert_eq!(simplified.constant_term(), rat(5));
}

#[test]
fn test_simplify_polynomial_negative() {
    let x = Polynomial::from_var(0);
    let neg_x = x.neg();
    let simplified = simplify_polynomial(&neg_x);

    // Leading coefficient should be positive after normalization
    let terms = simplified.terms();
    assert!(!terms.is_empty());
    assert!(terms[0].coeff.is_positive());
}

fn ineq_atom(kind: AtomKind, poly: Polynomial, is_even: bool) -> Atom {
    Atom::Ineq(IneqAtom {
        kind,
        factors: vec![PolyFactor { poly, is_even }],
        max_var: 0,
        bool_var: 0,
    })
}

// Regression test: `p < 0` and `-p < 0` (i.e. `p > 0`) are NOT the same
// constraint, so `eliminate_redundant` must not delete one of them as a
// duplicate of the other, even though they agree up to a constant factor.
#[test]
fn test_eliminate_redundant_does_not_conflate_negated_inequality() {
    let x = Polynomial::from_var(0);
    let neg_x = x.neg();

    let p_lt_0 = ineq_atom(AtomKind::Lt, x.clone(), false);
    let neg_p_lt_0 = ineq_atom(AtomKind::Lt, neg_x.clone(), false);

    let atoms = vec![p_lt_0, neg_p_lt_0];
    let redundant = eliminate_redundant(&atoms);
    assert!(
        redundant.is_empty(),
        "`x < 0` and `-x < 0` are complementary, not redundant: {redundant:?}"
    );
}

// `2*x < 0` is redundant with `x < 0` since scaling by a positive
// constant preserves the sign.
#[test]
fn test_eliminate_redundant_detects_positive_scalar_duplicate() {
    let x = Polynomial::from_var(0);
    let two_x = x.scale(&BigRational::from_integer(2.into()));

    let p_lt_0 = ineq_atom(AtomKind::Lt, x, false);
    let scaled_lt_0 = ineq_atom(AtomKind::Lt, two_x, false);

    let atoms = vec![p_lt_0, scaled_lt_0];
    let redundant = eliminate_redundant(&atoms);
    assert_eq!(redundant, vec![1]);
}

// For equality atoms, `p = 0` and `-p = 0` describe the same zero set,
// so they remain legitimately redundant.
#[test]
fn test_eliminate_redundant_still_merges_negated_equality() {
    let x = Polynomial::from_var(0);
    let neg_x = x.neg();

    let p_eq_0 = ineq_atom(AtomKind::Eq, x, false);
    let neg_p_eq_0 = ineq_atom(AtomKind::Eq, neg_x, false);

    let atoms = vec![p_eq_0, neg_p_eq_0];
    let redundant = eliminate_redundant(&atoms);
    assert_eq!(redundant, vec![1]);
}

#[test]
fn test_simplify_ineq_zero() {
    let zero = Polynomial::zero();
    let atom = IneqAtom::from_poly(zero, AtomKind::Eq);

    let result = simplify_ineq_atom(&atom);
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(true))));
}

#[test]
fn test_simplify_ineq_constant_eq() {
    let c = Polynomial::constant(rat(5));
    let atom = IneqAtom::from_poly(c, AtomKind::Eq);

    let result = simplify_ineq_atom(&atom);
    // 5 = 0 is false
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(false))));
}

#[test]
fn test_simplify_ineq_constant_gt() {
    let c = Polynomial::constant(rat(5));
    let atom = IneqAtom::from_poly(c, AtomKind::Gt);

    let result = simplify_ineq_atom(&atom);
    // 5 > 0 is true
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(true))));
}

#[test]
fn test_simplify_ineq_constant_lt() {
    let c = Polynomial::constant(rat(5));
    let atom = IneqAtom::from_poly(c, AtomKind::Lt);

    let result = simplify_ineq_atom(&atom);
    // 5 < 0 is false
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(false))));
}

#[test]
fn test_eliminate_redundant_none() {
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);

    let atoms = vec![
        Atom::Ineq(IneqAtom::from_poly(x, AtomKind::Gt)),
        Atom::Ineq(IneqAtom::from_poly(y, AtomKind::Lt)),
    ];

    let redundant = eliminate_redundant(&atoms);
    assert!(redundant.is_empty());
}

#[test]
fn test_simplify_ineq_negative_leading_var_flips_kind() {
    // -x < 0  is equivalent to  x > 0, NOT  x < 0.
    let x = Polynomial::from_var(0);
    let neg_x = x.neg();
    let atom = IneqAtom::from_poly(neg_x, AtomKind::Lt);

    let result = simplify_ineq_atom(&atom);
    match result {
        Some(SimplifiedAtom::Atom(Atom::Ineq(simplified))) => {
            assert_eq!(simplified.kind, AtomKind::Gt);
            assert_eq!(simplified.factors.len(), 1);
            // The stored polynomial itself is canonicalized to +x.
            assert!(simplified.factors[0].poly.terms()[0].coeff.is_positive());
        }
        other => panic!("expected simplified Gt atom, got {other:?}"),
    }
}

#[test]
fn test_simplify_ineq_negative_leading_var_gt_flips_to_lt() {
    // -x > 0  is equivalent to  x < 0.
    let x = Polynomial::from_var(0);
    let neg_x = x.neg();
    let atom = IneqAtom::from_poly(neg_x, AtomKind::Gt);

    let result = simplify_ineq_atom(&atom);
    match result {
        Some(SimplifiedAtom::Atom(Atom::Ineq(simplified))) => {
            assert_eq!(simplified.kind, AtomKind::Lt);
        }
        other => panic!("expected simplified Lt atom, got {other:?}"),
    }
}

#[test]
fn test_simplify_ineq_negative_constant_single_factor_lt() {
    // (-5) < 0 is TRUE (not the same as 5 < 0, which is false).
    let c = Polynomial::constant(rat(-5));
    let atom = IneqAtom::from_poly(c, AtomKind::Lt);

    let result = simplify_ineq_atom(&atom);
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(true))));
}

#[test]
fn test_simplify_ineq_negative_constant_single_factor_gt() {
    // (-5) > 0 is FALSE.
    let c = Polynomial::constant(rat(-5));
    let atom = IneqAtom::from_poly(c, AtomKind::Gt);

    let result = simplify_ineq_atom(&atom);
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(false))));
}

#[test]
fn test_simplify_ineq_negative_constant_eq_unaffected() {
    // (-5) = 0 is FALSE, regardless of sign tracking.
    let c = Polynomial::constant(rat(-5));
    let atom = IneqAtom::from_poly(c, AtomKind::Eq);

    let result = simplify_ineq_atom(&atom);
    assert!(matches!(result, Some(SimplifiedAtom::Trivial(false))));
}

#[test]
fn test_eliminate_redundant_duplicates() {
    let x = Polynomial::from_var(0);

    let atoms = vec![
        Atom::Ineq(IneqAtom::from_poly(x.clone(), AtomKind::Gt)),
        Atom::Ineq(IneqAtom::from_poly(x.clone(), AtomKind::Gt)),
        Atom::Ineq(IneqAtom::from_poly(x, AtomKind::Gt)),
    ];

    let redundant = eliminate_redundant(&atoms);
    assert_eq!(redundant.len(), 2); // Two duplicates found
    assert!(redundant.contains(&1));
    assert!(redundant.contains(&2));
}
