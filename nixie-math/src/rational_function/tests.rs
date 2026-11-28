//! `tests`: tests for `rational_function`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_rational_function_creation() {
    let num = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]); // x
    let den = Polynomial::from_coeffs_int(&[(1, &[])]); // 1
    let rf = RationalFunction::new(num, den);
    assert!(!rf.is_zero());
}

#[test]
#[should_panic(expected = "Denominator cannot be zero")]
fn test_rational_function_zero_denominator() {
    let num = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]); // x
    let den = Polynomial::zero();
    let _rf = RationalFunction::new(num, den);
}

#[test]
fn test_rational_function_addition() {
    // x/1 + 1/1 = (x + 1)/1
    let rf1 = RationalFunction::from_polynomial(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]), // x
    );
    let rf2 = RationalFunction::from_constant(rat(1));

    let sum = rf1 + rf2;
    let mut assignment = crate::prelude::FxHashMap::default();
    assignment.insert(0, rat(2));
    assert_eq!(
        sum.eval(&assignment)
            .expect("test operation should succeed"),
        rat(3)
    ); // 2 + 1 = 3
}

#[test]
fn test_rational_function_multiplication() {
    // (x/1) * (2/1) = (2x)/1
    let rf1 = RationalFunction::from_polynomial(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]), // x
    );
    let rf2 = RationalFunction::from_constant(rat(2));

    let prod = rf1 * rf2;
    let mut assignment = crate::prelude::FxHashMap::default();
    assignment.insert(0, rat(3));
    assert_eq!(
        prod.eval(&assignment)
            .expect("test operation should succeed"),
        rat(6)
    ); // 2 * 3 = 6
}

#[test]
fn test_rational_function_division() {
    // (x) / (x+1)
    let num = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]); // x
    let den = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[])]); // x + 1

    let rf = RationalFunction::new(num, den.clone());

    let mut assignment = crate::prelude::FxHashMap::default();
    assignment.insert(0, rat(2));
    assert_eq!(
        rf.eval(&assignment).expect("test operation should succeed"),
        BigRational::new(BigInt::from(2), BigInt::from(3))
    );
}

#[test]
fn test_rational_function_derivative() {
    // d/dx(x/(x+1)) = 1/(x+1)^2
    let num = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]); // x
    let den = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[])]); // x + 1

    let rf = RationalFunction::new(num, den);
    let deriv = rf.derivative(0);

    let mut assignment = crate::prelude::FxHashMap::default();
    assignment.insert(0, rat(1));
    // At x=1: derivative = 1/(1+1)^2 = 1/4
    assert_eq!(
        deriv
            .eval(&assignment)
            .expect("test operation should succeed"),
        BigRational::new(BigInt::from(1), BigInt::from(4))
    );
}

#[test]
fn test_rational_function_reduction() {
    // (x^2 - 1) / (x - 1) should reduce to (x + 1) / 1
    let num = Polynomial::from_coeffs_int(&[
        (1, &[(0, 2)]), // x^2
        (-1, &[]),      // -1
    ]);
    let den = Polynomial::from_coeffs_int(&[
        (1, &[(0, 1)]), // x
        (-1, &[]),      // -1
    ]);

    let rf = RationalFunction::new(num, den);

    // Should be reduced
    let mut assignment = crate::prelude::FxHashMap::default();
    assignment.insert(0, rat(2));
    assert_eq!(
        rf.eval(&assignment).expect("test operation should succeed"),
        rat(3)
    ); // (x + 1) at x=2 is 3
}

#[test]
fn test_rational_function_is_constant() {
    let rf = RationalFunction::from_constant(rat(5));
    assert!(rf.is_constant());

    let rf2 = RationalFunction::from_polynomial(
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]), // x
    );
    assert!(!rf2.is_constant());
}

#[test]
fn test_rational_function_negation() {
    let rf = RationalFunction::from_constant(rat(5));
    let neg_rf = -rf;

    let assignment = crate::prelude::FxHashMap::default();
    assert_eq!(
        neg_rf
            .eval(&assignment)
            .expect("test operation should succeed"),
        rat(-5)
    );
}
