//! `tests`: tests for `delta_rational`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_delta_basic() {
    let d = DeltaRational::delta();
    assert_eq!(d.rational, BigRational::zero());
    assert_eq!(d.delta_coeff, 1);
}

#[test]
fn test_delta_add() {
    let a = DeltaRational::new(rat(5), 2); // 5 + 2δ
    let b = DeltaRational::new(rat(3), -1); // 3 - δ
    let c = DeltaRational::add(&a, &b); // 8 + δ

    assert_eq!(c.rational, rat(8));
    assert_eq!(c.delta_coeff, 1);
}

#[test]
fn test_delta_sub() {
    let a = DeltaRational::new(rat(5), 2); // 5 + 2δ
    let b = DeltaRational::new(rat(3), -1); // 3 - δ
    let c = DeltaRational::sub(&a, &b); // 2 + 3δ

    assert_eq!(c.rational, rat(2));
    assert_eq!(c.delta_coeff, 3);
}

#[test]
fn test_delta_cmp() {
    let a = DeltaRational::new(rat(5), 0); // 5
    let b = DeltaRational::new(rat(5), 1); // 5 + δ
    let c = DeltaRational::new(rat(5), -1); // 5 - δ

    assert!(a < b);
    assert!(c < a);
    assert!(c < b);
}

#[test]
fn test_delta_zero_cmp() {
    let zero = DeltaRational::zero();
    let delta = DeltaRational::delta();
    let minus_delta = DeltaRational::new(rat(0), -1);

    assert!(minus_delta < zero);
    assert!(zero < delta);
    assert!(minus_delta < delta);
}

#[test]
fn test_delta_sign() {
    let pos = DeltaRational::new(rat(5), 0);
    let neg = DeltaRational::new(rat(-5), 0);
    let delta_pos = DeltaRational::delta();
    let delta_neg = DeltaRational::new(rat(0), -1);

    assert!(pos.is_positive());
    assert!(neg.is_negative());
    assert!(delta_pos.is_positive());
    assert!(delta_neg.is_negative());
}

#[test]
fn test_delta_mul_rational() {
    let a = DeltaRational::new(rat(5), 2); // 5 + 2δ
    let b = a.mul_rational(&rat(3)); // 15 + 6δ

    assert_eq!(b.rational, rat(15));
    assert_eq!(b.delta_coeff, 6);
}

#[test]
fn test_delta_negate() {
    let a = DeltaRational::new(rat(5), 2); // 5 + 2δ
    let b = a.negate(); // -5 - 2δ

    assert_eq!(b.rational, rat(-5));
    assert_eq!(b.delta_coeff, -2);
}

#[test]
fn test_delta_div_rational_exact() {
    // 6 + 6δ divided by 2 is exactly 3 + 3δ.
    let a = DeltaRational::new(rat(6), 6);
    let b = a.div_rational(&rat(2)).expect("nonzero divisor");

    assert_eq!(b.rational, rat(3));
    assert_eq!(b.delta_coeff, 3);
}

#[test]
fn test_delta_div_rational_inexact_integer_preserves_sign() {
    // Regression test for MATH-5: (a + δ) / 2 must NOT truncate the
    // infinitesimal coefficient to 0 via i64 integer division; it must
    // preserve the sign of the infinitesimal part instead.
    let a = DeltaRational::new(rat(4), 1); // 4 + δ
    let b = a.div_rational(&rat(2)).expect("nonzero divisor");

    assert_eq!(b.rational, rat(2));
    // Must remain strictly positive infinitesimal (not truncated to 0).
    assert!(b.delta_coeff > 0, "infinitesimal sign must be preserved");
}

#[test]
fn test_delta_div_rational_negative_inexact_integer_preserves_sign() {
    // (a - δ) / 3 must preserve the negative sign, not truncate to 0.
    let a = DeltaRational::new(rat(9), -1); // 9 - δ
    let b = a.div_rational(&rat(3)).expect("nonzero divisor");

    assert_eq!(b.rational, rat(3));
    assert!(b.delta_coeff < 0, "infinitesimal sign must be preserved");
}

#[test]
fn test_delta_div_rational_by_negative_integer_flips_sign() {
    // (a + δ) / -2: same_sign is false since delta_coeff > 0 but r is
    // negative, so the result's infinitesimal must be negative.
    let a = DeltaRational::new(rat(4), 1); // 4 + δ
    let b = a.div_rational(&rat(-2)).expect("nonzero divisor");

    assert_eq!(b.rational, rat(-2));
    assert!(b.delta_coeff < 0);
}

#[test]
fn test_delta_div_rational_zero_delta_is_exact() {
    let a = DeltaRational::new(rat(10), 0);
    let b = a.div_rational(&rat(4)).expect("nonzero divisor");

    assert_eq!(
        b.rational,
        BigRational::new(BigInt::from(10), BigInt::from(4))
    );
    assert_eq!(b.delta_coeff, 0);
}

#[test]
fn test_delta_div_rational_by_zero_is_none() {
    let a = DeltaRational::new(rat(5), 1);
    assert!(a.div_rational(&rat(0)).is_none());
}
