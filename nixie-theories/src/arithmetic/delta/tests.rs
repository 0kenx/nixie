//! `tests`: tests for `delta`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_delta_rational_basic() {
    let a = DeltaRational::from_rational(Rational64::from_integer(5));
    let b = DeltaRational::from_rational(Rational64::from_integer(3));

    assert!(a > b);
    assert_eq!(a - b, DeltaRational::from(2));
}

#[test]
fn test_delta_rational_with_epsilon() {
    let five = DeltaRational::from(5);
    let five_minus_eps = DeltaRational::new(Rational64::from_integer(5), -Rational64::one());
    let five_plus_eps = DeltaRational::new(Rational64::from_integer(5), Rational64::one());

    assert!(five_minus_eps < five);
    assert!(five < five_plus_eps);
    assert!(five_minus_eps < five_plus_eps);
}

#[test]
fn test_delta_is_positive_negative() {
    let eps = DeltaRational::epsilon();
    let neg_eps = DeltaRational::neg_epsilon();
    let zero = DeltaRational::zero();

    assert!(eps.is_positive());
    assert!(!eps.is_negative());

    assert!(neg_eps.is_negative());
    assert!(!neg_eps.is_positive());

    assert!(zero.is_zero());
    assert!(!zero.is_positive());
    assert!(!zero.is_negative());
}

#[test]
fn test_delta_floor_ceil() {
    // 5 - ε should have floor 4, ceil 5
    let five_minus_eps = DeltaRational::new(Rational64::from_integer(5), -Rational64::one());
    assert_eq!(five_minus_eps.floor(), 4);
    assert_eq!(five_minus_eps.ceil(), 5);

    // 5 + ε should have floor 5, ceil 6
    let five_plus_eps = DeltaRational::new(Rational64::from_integer(5), Rational64::one());
    assert_eq!(five_plus_eps.floor(), 5);
    assert_eq!(five_plus_eps.ceil(), 6);

    // 5.5 should have floor 5, ceil 6 (delta doesn't matter)
    let five_point_five = DeltaRational::from_rational(Rational64::new(11, 2));
    assert_eq!(five_point_five.floor(), 5);
    assert_eq!(five_point_five.ceil(), 6);
}

#[test]
fn test_delta_arithmetic() {
    let a = DeltaRational::new(Rational64::from_integer(3), Rational64::one());
    let b = DeltaRational::new(Rational64::from_integer(2), -Rational64::one());

    // (3 + δ) + (2 - δ) = 5
    let sum = a + b;
    assert_eq!(sum.real, Rational64::from_integer(5));
    assert_eq!(sum.delta, Rational64::zero());

    // (3 + δ) - (2 - δ) = 1 + 2δ
    let diff = a - b;
    assert_eq!(diff.real, Rational64::from_integer(1));
    assert_eq!(diff.delta, Rational64::from_integer(2));

    // (3 + δ) * 2 = 6 + 2δ
    let scaled = a * Rational64::from_integer(2);
    assert_eq!(scaled.real, Rational64::from_integer(6));
    assert_eq!(scaled.delta, Rational64::from_integer(2));
}

#[test]
fn test_mul_r64_fast() {
    // Integer × integer: fast-path must equal `Ratio::mul` and stay reduced.
    assert_eq!(
        mul_r64_fast(Rational64::from_integer(6), Rational64::from_integer(7)),
        Rational64::from_integer(42)
    );
    assert_eq!(
        mul_r64_fast(Rational64::from_integer(-4), Rational64::from_integer(5)),
        Rational64::from_integer(-20)
    );
    assert_eq!(
        mul_r64_fast(Rational64::from_integer(0), Rational64::from_integer(9)),
        Rational64::from_integer(0)
    );
    // Fraction × integer falls back to `Ratio::mul`.
    let half = Rational64::new(1, 2);
    assert_eq!(
        mul_r64_fast(half, Rational64::from_integer(6)),
        Rational64::from_integer(3)
    );
    // Fraction × fraction: full reduction.
    assert_eq!(
        mul_r64_fast(Rational64::new(2, 3), Rational64::new(3, 4)),
        Rational64::new(1, 2)
    );
    // The fast-path result must satisfy the canonical-form invariant
    // (reduced, positive denominator) so downstream `Ratio` ops stay sound.
    let p = mul_r64_fast(Rational64::from_integer(-3), Rational64::from_integer(-2));
    assert_eq!(*p.numer(), 6);
    assert_eq!(*p.denom(), 1);
}
