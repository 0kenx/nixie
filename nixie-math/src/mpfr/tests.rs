//! `tests`: tests for `mpfr`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

const EPSILON: f64 = 1e-10;

fn approx_eq(a: f64, b: f64) -> bool {
    (a - b).abs() < EPSILON || (a.is_nan() && b.is_nan())
}

#[test]
fn test_precision_constants() {
    assert_eq!(Precision::DOUBLE.bits(), 53);
    assert_eq!(Precision::EXTENDED.bits(), 64);
    assert_eq!(Precision::QUAD.bits(), 113);
    assert_eq!(Precision::HIGH.bits(), 256);
}

#[test]
fn test_from_f64_basic() {
    let prec = Precision::new(64);
    let f = ArbitraryFloat::from_f64(core::f64::consts::PI, prec);
    let back = f.to_f64(RoundingMode::RoundNearest);
    assert!(approx_eq(back, core::f64::consts::PI));
}

#[test]
fn test_from_f64_special_values() {
    let prec = Precision::new(64);

    let nan = ArbitraryFloat::from_f64(f64::NAN, prec);
    assert!(nan.is_nan());

    let pos_inf = ArbitraryFloat::from_f64(f64::INFINITY, prec);
    assert!(pos_inf.is_pos_infinity());

    let neg_inf = ArbitraryFloat::from_f64(f64::NEG_INFINITY, prec);
    assert!(neg_inf.is_neg_infinity());

    let zero = ArbitraryFloat::from_f64(0.0, prec);
    assert!(zero.is_zero());
}

#[test]
fn test_addition() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(1.5, prec);
    let b = ArbitraryFloat::from_f64(2.5, prec);
    let sum = ArbitraryFloat::add(&a, &b, RoundingMode::RoundNearest);
    assert!(approx_eq(sum.to_f64(RoundingMode::RoundNearest), 4.0));
}

#[test]
fn test_subtraction() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(5.0, prec);
    let b = ArbitraryFloat::from_f64(3.0, prec);
    let diff = ArbitraryFloat::sub(&a, &b, RoundingMode::RoundNearest);
    assert!(approx_eq(diff.to_f64(RoundingMode::RoundNearest), 2.0));
}

#[test]
fn test_multiplication() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(3.0, prec);
    let b = ArbitraryFloat::from_f64(4.0, prec);
    let prod = ArbitraryFloat::mul(&a, &b, RoundingMode::RoundNearest);
    assert!(approx_eq(prod.to_f64(RoundingMode::RoundNearest), 12.0));
}

#[test]
fn test_division() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(10.0, prec);
    let b = ArbitraryFloat::from_f64(4.0, prec);
    let quot = ArbitraryFloat::div(&a, &b, RoundingMode::RoundNearest);
    assert!(approx_eq(quot.to_f64(RoundingMode::RoundNearest), 2.5));
}

#[test]
fn test_sqrt() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(4.0, prec);
    let root = a.sqrt(RoundingMode::RoundNearest);
    assert!(approx_eq(root.to_f64(RoundingMode::RoundNearest), 2.0));
}

#[test]
fn test_sqrt_2() {
    let prec = Precision::new(128);
    let a = ArbitraryFloat::from_f64(2.0, prec);
    let root = a.sqrt(RoundingMode::RoundNearest);
    let expected = 2.0f64.sqrt();
    let result = root.to_f64(RoundingMode::RoundNearest);
    assert!(
        (result - expected).abs() < 1e-14,
        "sqrt(2) = {}, expected {}",
        result,
        expected
    );
}

#[test]
fn test_negation() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(5.0, prec);
    let neg_a = a.neg();
    assert!(approx_eq(neg_a.to_f64(RoundingMode::RoundNearest), -5.0));
}

#[test]
fn test_abs() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(-5.0, prec);
    let abs_a = a.abs();
    assert!(approx_eq(abs_a.to_f64(RoundingMode::RoundNearest), 5.0));
}

#[test]
fn test_comparison() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(3.0, prec);
    let b = ArbitraryFloat::from_f64(5.0, prec);
    let c = ArbitraryFloat::from_f64(3.0, prec);

    assert!(a < b);
    assert!(b > a);
    assert!(a == c);
    assert!(a <= c);
    assert!(a >= c);
}

#[test]
fn test_comparison_with_nan() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(3.0, prec);
    let nan = ArbitraryFloat::nan(prec);

    assert!(a.partial_compare(&nan).is_none());
    assert!(nan.partial_compare(&a).is_none());
    assert!(nan.partial_compare(&nan).is_none());
}

#[test]
fn test_infinity_operations() {
    let prec = Precision::new(64);
    let pos_inf = ArbitraryFloat::pos_infinity(prec);
    let neg_inf = ArbitraryFloat::neg_infinity(prec);
    let one = ArbitraryFloat::from_f64(1.0, prec);

    // inf + 1 = inf
    let sum = ArbitraryFloat::add(&pos_inf, &one, RoundingMode::RoundNearest);
    assert!(sum.is_pos_infinity());

    // inf + (-inf) = NaN
    let sum2 = ArbitraryFloat::add(&pos_inf, &neg_inf, RoundingMode::RoundNearest);
    assert!(sum2.is_nan());

    // inf * 2 = inf
    let two = ArbitraryFloat::from_f64(2.0, prec);
    let prod = ArbitraryFloat::mul(&pos_inf, &two, RoundingMode::RoundNearest);
    assert!(prod.is_pos_infinity());

    // inf * 0 = NaN
    let zero = ArbitraryFloat::zero(prec);
    let prod2 = ArbitraryFloat::mul(&pos_inf, &zero, RoundingMode::RoundNearest);
    assert!(prod2.is_nan());
}

#[test]
fn test_zero_operations() {
    let prec = Precision::new(64);
    let zero = ArbitraryFloat::zero(prec);
    let one = ArbitraryFloat::from_f64(1.0, prec);

    // 0 + 1 = 1
    let sum = ArbitraryFloat::add(&zero, &one, RoundingMode::RoundNearest);
    assert!(approx_eq(sum.to_f64(RoundingMode::RoundNearest), 1.0));

    // 0 * 1 = 0
    let prod = ArbitraryFloat::mul(&zero, &one, RoundingMode::RoundNearest);
    assert!(prod.is_zero());

    // 1 / 0 = inf
    let quot = ArbitraryFloat::div(&one, &zero, RoundingMode::RoundNearest);
    assert!(quot.is_pos_infinity());

    // 0 / 0 = NaN
    let quot2 = ArbitraryFloat::div(&zero, &zero, RoundingMode::RoundNearest);
    assert!(quot2.is_nan());
}

#[test]
fn test_operator_overloads() {
    let prec = Precision::new(64);
    let a = ArbitraryFloat::from_f64(10.0, prec);
    let b = ArbitraryFloat::from_f64(3.0, prec);

    let sum = a.clone() + b.clone();
    assert!(approx_eq(sum.to_f64(RoundingMode::RoundNearest), 13.0));

    let diff = a.clone() - b.clone();
    assert!(approx_eq(diff.to_f64(RoundingMode::RoundNearest), 7.0));

    let prod = a.clone() * b.clone();
    assert!(approx_eq(prod.to_f64(RoundingMode::RoundNearest), 30.0));

    let quot = a.clone() / b.clone();
    let result = quot.to_f64(RoundingMode::RoundNearest);
    assert!(
        (result - 10.0 / 3.0).abs() < 1e-10,
        "10/3 = {}, expected {}",
        result,
        10.0 / 3.0
    );

    let neg = -a;
    assert!(approx_eq(neg.to_f64(RoundingMode::RoundNearest), -10.0));
}

#[test]
fn test_context() {
    let ctx = ArbitraryFloatContext::new(Precision::new(128), RoundingMode::RoundNearest);

    let a = ctx.float_from_f64(3.5);
    let b = ctx.float_from_f64(2.25);

    let sum = ctx.add(&a, &b);
    assert!(approx_eq(
        sum.to_f64(RoundingMode::RoundNearest),
        3.5 + 2.25
    ));

    let sqrt_2 = ctx.sqrt(&ctx.float_from_f64(2.0));
    assert!((sqrt_2.to_f64(RoundingMode::RoundNearest) - 2.0f64.sqrt()).abs() < 1e-14);
}

#[test]
fn test_from_str() {
    let prec = Precision::new(64);

    let nan = ArbitraryFloat::from_str("NaN", prec).expect("serialization failed");
    assert!(nan.is_nan());

    let inf = ArbitraryFloat::from_str("inf", prec).expect("serialization failed");
    assert!(inf.is_pos_infinity());

    let neg_inf = ArbitraryFloat::from_str("-inf", prec).expect("serialization failed");
    assert!(neg_inf.is_neg_infinity());

    let val = ArbitraryFloat::from_str("3.5", prec).expect("serialization failed");
    assert!(approx_eq(val.to_f64(RoundingMode::RoundNearest), 3.5));
}

#[test]
fn test_high_precision() {
    // Test that higher precision gives more accurate results
    let low_prec = Precision::new(53);
    let high_prec = Precision::new(256);

    // Compute 1/3 * 3 at different precisions
    let one_low = ArbitraryFloat::from_f64(1.0, low_prec);
    let three_low = ArbitraryFloat::from_f64(3.0, low_prec);
    let div_low = ArbitraryFloat::div(&one_low, &three_low, RoundingMode::RoundNearest);
    let result_low = ArbitraryFloat::mul(&div_low, &three_low, RoundingMode::RoundNearest);

    let one_high = ArbitraryFloat::from_f64(1.0, high_prec);
    let three_high = ArbitraryFloat::from_f64(3.0, high_prec);
    let div_high = ArbitraryFloat::div(&one_high, &three_high, RoundingMode::RoundNearest);
    let result_high = ArbitraryFloat::mul(&div_high, &three_high, RoundingMode::RoundNearest);

    // Both should be close to 1, but high precision should be closer
    let error_low = (result_low.to_f64(RoundingMode::RoundNearest) - 1.0).abs();
    let error_high = (result_high.to_f64(RoundingMode::RoundNearest) - 1.0).abs();

    assert!(
        error_high <= error_low + 1e-15,
        "High precision error {} should be <= low precision error {}",
        error_high,
        error_low
    );
}

#[test]
fn test_display() {
    let prec = Precision::new(64);

    let nan = ArbitraryFloat::nan(prec);
    assert_eq!(format!("{}", nan), "NaN");

    let pos_inf = ArbitraryFloat::pos_infinity(prec);
    assert_eq!(format!("{}", pos_inf), "+Inf");

    let neg_inf = ArbitraryFloat::neg_infinity(prec);
    assert_eq!(format!("{}", neg_inf), "-Inf");
}
