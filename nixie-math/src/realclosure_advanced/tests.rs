//! `tests`: tests for `realclosure_advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_engine_creation() {
    let engine = RealClosureAdvanced::default_config();
    assert_eq!(engine.stats().sign_determinations, 0);
}

#[test]
fn test_algebraic_from_rational() {
    let num = AlgebraicNumber::from_rational(BigRational::from(BigInt::from(3)));

    assert!(num.is_rational());
    assert_eq!(num.as_rational(), Some(BigRational::from(BigInt::from(3))));
}

#[test]
fn test_sign_determination() {
    let mut engine = RealClosureAdvanced::default_config();

    let positive = AlgebraicNumber::from_rational(BigRational::from(BigInt::from(5)));
    let negative = AlgebraicNumber::from_rational(BigRational::from(BigInt::from(-3)));

    assert_eq!(engine.sign(&positive), 1);
    assert_eq!(engine.sign(&negative), -1);
    assert_eq!(engine.stats().sign_determinations, 2);
}

#[test]
fn test_compare() {
    let mut engine = RealClosureAdvanced::default_config();

    let a = AlgebraicNumber::from_rational(BigRational::from(BigInt::from(3)));
    let b = AlgebraicNumber::from_rational(BigRational::from(BigInt::from(5)));

    assert_eq!(engine.compare(&a, &b), core::cmp::Ordering::Less);
    assert_eq!(engine.stats().comparisons, 1);
}

#[test]
fn test_thom_encoding() {
    let mut engine = RealClosureAdvanced::default_config();

    let num = AlgebraicNumber::from_rational(BigRational::zero());
    let encoding = engine.thom_encoding(&num);

    assert!(encoding.is_valid());
    assert_eq!(engine.stats().thom_encodings, 1);
}

#[test]
fn test_refine_interval() {
    let mut engine = RealClosureAdvanced::default_config();

    let mut num = AlgebraicNumber::new(
        vec![
            BigRational::one(),
            BigRational::zero(),
            -BigRational::from(BigInt::from(2)),
        ], // x^2 - 2
        BigRational::one(),
        BigRational::from(BigInt::from(2)),
    );

    let initial_width = &num.upper - &num.lower;
    engine.refine_interval(&mut num);
    let final_width = &num.upper - &num.lower;

    assert!(final_width < initial_width);
    assert_eq!(engine.stats().refinements, 1);
}
