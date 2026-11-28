//! `tests`: tests for `assignment`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_assignment_basic() {
    let mut a = Assignment::new();

    // Ensure variables
    a.ensure_bool_var(5);
    assert_eq!(a.num_bool_vars(), 6);

    a.ensure_arith_var(3);
    assert_eq!(a.num_arith_vars(), 4);
}

#[test]
fn test_assignment_bool() {
    let mut a = Assignment::with_capacity(0, 10);

    // Initial state
    assert!(a.bool_value(5).is_undef());
    assert!(!a.is_bool_assigned(5));

    // Assign
    a.assign(Literal::positive(5), Justification::Decision);
    assert!(a.bool_value(5).is_true());
    assert!(a.is_bool_assigned(5));

    // Literal value
    assert!(a.lit_value(Literal::positive(5)).is_true());
    assert!(a.lit_value(Literal::negative(5)).is_false());
}

#[test]
fn test_assignment_levels() {
    let mut a = Assignment::with_capacity(0, 10);

    // Level 0
    a.assign(Literal::positive(0), Justification::Unit);
    assert_eq!(a.level(), 0);

    // Push level 1
    a.push_level();
    assert_eq!(a.level(), 1);
    a.assign(Literal::positive(1), Justification::Decision);

    // Push level 2
    a.push_level();
    assert_eq!(a.level(), 2);
    a.assign(Literal::positive(2), Justification::Propagation(0));

    // Pop back to level 1
    let unassigned = a.pop_level(1);
    assert_eq!(a.level(), 1);
    assert!(a.bool_value(2).is_undef());
    assert!(a.bool_value(1).is_true());
    assert!(a.bool_value(0).is_true());
    assert_eq!(unassigned.len(), 1);

    // Pop back to level 0
    let unassigned = a.pop_level(0);
    assert_eq!(a.level(), 0);
    assert!(a.bool_value(1).is_undef());
    assert!(a.bool_value(0).is_true()); // Level 0 assignment remains
    assert_eq!(unassigned.len(), 1);
}

#[test]
fn test_assignment_arith() {
    let mut a = Assignment::with_capacity(5, 0);

    // Initial state
    assert!(!a.is_arith_assigned(2));
    assert!(a.arith_value(2).is_none());

    // Assign
    let val = BigRational::from_integer(num_bigint::BigInt::from(42));
    a.set_arith(2, val.clone());
    assert!(a.is_arith_assigned(2));
    assert_eq!(a.arith_value(2), Some(&val));

    // Unset
    a.unset_arith(2);
    assert!(!a.is_arith_assigned(2));
}

/// An algebraic slot is **assigned** but has no rational value: the exact
/// combination `next_arith_var` / `is_complete` depend on.
#[test]
fn test_algebraic_slot_is_assigned_but_has_no_rational_value() {
    use nixie_math::polynomial::Polynomial;

    let mut a = Assignment::with_capacity(2, 0);
    let x2_minus_2 = Polynomial::univariate(
        0,
        &[
            BigRational::from_integer(num_bigint::BigInt::from(-2)),
            BigRational::from_integer(num_bigint::BigInt::from(0)),
            BigRational::from_integer(num_bigint::BigInt::from(1)),
        ],
    );
    let sqrt2 = CadPoint::algebraic(
        BigRational::from_integer(num_bigint::BigInt::from(1)),
        BigRational::from_integer(num_bigint::BigInt::from(2)),
        x2_minus_2.clone(),
        2,
    );
    a.set_arith_point(0, sqrt2);

    assert!(
        a.is_arith_assigned(0),
        "an algebraic slot must count as assigned, or the search never terminates"
    );
    assert!(a.arith_value(0).is_none(), "no rational is √2");
    assert!(a.arith_point(0).is_some());
    assert!(a.has_algebraic_value());

    // Sign is exact at the root, and `eval_poly` refuses to round.
    assert_eq!(a.eval_poly_sign(&x2_minus_2), Some(0));
    assert!(a.eval_poly(&x2_minus_2).is_none());

    // x - 1 is positive at √2 ≈ 1.414.
    let x_minus_1 = Polynomial::univariate(
        0,
        &[
            BigRational::from_integer(num_bigint::BigInt::from(-1)),
            BigRational::from_integer(num_bigint::BigInt::from(1)),
        ],
    );
    assert_eq!(a.eval_poly_sign(&x_minus_1), Some(1));

    // Unsetting clears it, and a rational overwrite clears the flag.
    a.unset_arith(0);
    assert!(!a.is_arith_assigned(0));
    assert!(!a.has_algebraic_value());
}

/// Two algebraic values leave a genuinely multivariate real-algebraic
/// problem, which must answer "undecided" rather than guess.
#[test]
fn test_two_algebraic_values_make_a_product_undecidable() {
    use nixie_math::polynomial::Polynomial;

    fn rat(n: i64) -> BigRational {
        BigRational::from_integer(num_bigint::BigInt::from(n))
    }

    let mut a = Assignment::with_capacity(2, 0);
    a.set_arith_point(
        0,
        CadPoint::algebraic(
            rat(1),
            rat(2),
            Polynomial::univariate(0, &[rat(-2), rat(0), rat(1)]),
            2,
        ),
    );
    a.set_arith_point(
        1,
        CadPoint::algebraic(
            rat(1),
            rat(2),
            Polynomial::univariate(1, &[rat(-3), rat(0), rat(1)]),
            2,
        ),
    );

    let xy = Polynomial::mul(&Polynomial::from_var(0), &Polynomial::from_var(1));
    assert_eq!(
        a.eval_poly_sign(&xy),
        None,
        "√2 · √3 needs multivariate algebraic arithmetic this crate does not have"
    );
}

#[test]
fn test_assignment_feasible() {
    let mut a = Assignment::with_capacity(5, 0);

    // Initial state is reals
    assert!(
        a.feasible(0)
            .expect("test operation should succeed")
            .is_reals()
    );

    // Restrict
    let constraint = IntervalSet::from_interval(nixie_math::interval::Interval::closed(
        BigRational::from_integer(num_bigint::BigInt::from(0)),
        BigRational::from_integer(num_bigint::BigInt::from(10)),
    ));
    a.restrict_feasible(0, &constraint);
    assert!(
        !a.feasible(0)
            .expect("test operation should succeed")
            .is_reals()
    );

    // Reset
    a.reset_feasible(0);
    assert!(
        a.feasible(0)
            .expect("test operation should succeed")
            .is_reals()
    );
}
