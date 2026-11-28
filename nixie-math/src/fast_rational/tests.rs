//! `tests`: tests for `fast_rational`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::collections::hash_map::DefaultHasher;

fn small(n: i64, d: i64) -> FastRational {
    FastRational::new_small(n, d)
}

fn fr(n: i64) -> FastRational {
    FastRational::from(n)
}

fn hash_of(val: &FastRational) -> u64 {
    let mut h = DefaultHasher::new();
    val.hash(&mut h);
    h.finish()
}

// ======== Construction and normalization ========

#[test]
fn test_new_small_normalization() {
    // 2/4 -> 1/2
    let r = small(2, 4);
    assert_eq!(r, small(1, 2));
}

#[test]
fn test_new_small_negative_den() {
    // 3/(-5) -> -3/5
    let r = small(3, -5);
    assert_eq!(r, small(-3, 5));
}

#[test]
fn test_new_small_zero() {
    let r = small(0, 42);
    assert_eq!(r, FastRational::zero());
}

#[test]
fn test_from_i64() {
    let r = FastRational::from(7i64);
    assert_eq!(r, small(7, 1));
}

#[test]
fn test_from_tuple() {
    let r = FastRational::from((6i64, 4i64));
    assert_eq!(r, small(3, 2));
}

#[test]
fn test_from_bigrational() {
    let br = BigRational::new(BigInt::from(10), BigInt::from(4));
    let r = FastRational::from(br);
    assert_eq!(r, small(5, 2));
}

// ======== Arithmetic ========

#[test]
fn test_add() {
    // 1/2 + 1/3 = 5/6
    let a = small(1, 2);
    let b = small(1, 3);
    assert_eq!(&a + &b, small(5, 6));
}

#[test]
fn test_sub() {
    // 3/4 - 1/4 = 1/2
    let a = small(3, 4);
    let b = small(1, 4);
    assert_eq!(&a - &b, small(1, 2));
}

#[test]
fn test_mul() {
    // 2/3 * 3/4 = 1/2
    let a = small(2, 3);
    let b = small(3, 4);
    assert_eq!(&a * &b, small(1, 2));
}

#[test]
fn test_div() {
    // (2/3) / (4/5) = 10/12 = 5/6
    let a = small(2, 3);
    let b = small(4, 5);
    assert_eq!(&a / &b, small(5, 6));
}

#[test]
fn test_neg() {
    let r = small(3, 5);
    assert_eq!(-r, small(-3, 5));
}

#[test]
fn test_add_assign() {
    let mut a = small(1, 2);
    a += small(1, 3);
    assert_eq!(a, small(5, 6));
}

#[test]
fn test_mul_assign() {
    let mut a = small(2, 3);
    a *= small(3, 4);
    assert_eq!(a, small(1, 2));
}

// ======== Overflow -> Big fallback ========

#[test]
fn test_overflow_to_big() {
    let big_val = i64::MAX;
    let a = fr(big_val);
    let b = fr(big_val);
    let result = &a + &b;
    // Should not panic, should promote to Big
    let expected = BigRational::from_integer(BigInt::from(big_val))
        + BigRational::from_integer(BigInt::from(big_val));
    assert_eq!(result.to_big_rational(), expected);
}

// ======== Comparison ========

#[test]
fn test_ord() {
    assert!(small(1, 3) < small(1, 2));
    assert!(small(-1, 2) < small(1, 2));
    assert!(small(0, 1) == FastRational::zero());
}

#[test]
fn test_eq_cross_representation() {
    // Small(1/2) vs Big(1/2) should be equal
    let s = small(1, 2);
    let b = FastRational::Big(Box::new(BigRational::new(BigInt::from(1), BigInt::from(2))));
    assert_eq!(s, b);
}

// ======== Hash consistency ========

#[test]
fn test_hash_consistency() {
    let s = small(1, 2);
    let b = FastRational::Big(Box::new(BigRational::new(BigInt::from(1), BigInt::from(2))));
    assert_eq!(hash_of(&s), hash_of(&b));
}

// ======== Signed, Zero, One ========

#[test]
fn test_zero_one() {
    assert!(FastRational::zero().is_zero());
    assert!(FastRational::one().is_one());
    assert!(!FastRational::zero().is_one());
    assert!(!FastRational::one().is_zero());
}

#[test]
fn test_signed() {
    assert!(small(3, 5).is_positive());
    assert!(small(-3, 5).is_negative());
    assert!(!FastRational::zero().is_positive());
    assert!(!FastRational::zero().is_negative());
}

#[test]
fn test_abs() {
    assert_eq!(small(-3, 5).abs(), small(3, 5));
    assert_eq!(small(3, 5).abs(), small(3, 5));
}

// ======== Misc methods ========

#[test]
fn test_recip() {
    assert_eq!(small(3, 5).recip(), Some(small(5, 3)));
    assert_eq!(FastRational::zero().recip(), None);
}

#[test]
fn test_floor_ceil() {
    // 7/3 = 2.333...
    let r = small(7, 3);
    assert_eq!(r.floor(), BigInt::from(2));
    assert_eq!(r.ceil(), BigInt::from(3));

    // -7/3 = -2.333...
    let r = small(-7, 3);
    assert_eq!(r.floor(), BigInt::from(-3));
    assert_eq!(r.ceil(), BigInt::from(-2));
}

#[test]
fn test_ceil_i64_max_boundary_no_overflow() {
    // Regression test for MATH-6: the naive `(num + den - 1) / den`
    // formula overflows i64 when num is close to i64::MAX. `new_small`
    // reduces to lowest terms via gcd, so use a numerator/denominator
    // pair that stays in reduced form near i64::MAX (i64::MAX is odd,
    // so gcd(i64::MAX, 2) == 1 and the value survives reduction as
    // exactly `Small { num: i64::MAX, den: 2 }`, the case cited by the
    // finding).
    let r = FastRational::new_small(i64::MAX, 2);
    let big = r.to_big_rational();
    assert_eq!(r.ceil(), crate::rational::ceil(&big));
    assert_eq!(r.floor(), crate::rational::floor(&big));
    // Sanity: ceil == floor + 1 since i64::MAX/2 is non-integer.
    assert_eq!(r.ceil(), r.floor() + BigInt::from(1));
}

#[test]
fn test_ceil_i64_min_boundary() {
    // Negative boundary: i64::MIN / 2 is exact (no rounding needed),
    // must not overflow or panic.
    let r = FastRational::new_small(i64::MIN, 2);
    assert_eq!(r.ceil(), BigInt::from(i64::MIN / 2));
    assert_eq!(r.floor(), BigInt::from(i64::MIN / 2));
}

#[test]
fn test_ceil_large_positive_non_integer() {
    // Large odd numerator over a larger denominator, near the i64
    // boundary, to exercise the div_ceil path without triggering the
    // `den == 1` fast path.
    let r = FastRational::new_small(i64::MAX - 1, 4);
    let ceil = r.ceil();
    let floor = r.floor();
    // ceil - floor is 0 (exact) or 1 (fractional); verify consistency
    // via BigRational cross-check rather than duplicating arithmetic.
    let big = r.to_big_rational();
    let expected_floor = crate::rational::floor(&big);
    let expected_ceil = crate::rational::ceil(&big);
    assert_eq!(floor, expected_floor);
    assert_eq!(ceil, expected_ceil);
}

#[test]
fn test_to_f64() {
    let r = small(1, 2);
    assert!((r.to_f64() - 0.5).abs() < 1e-10);
}

#[test]
fn test_to_big_rational_roundtrip() {
    let r = small(7, 13);
    let big = r.to_big_rational();
    let back = FastRational::from_big(big);
    assert_eq!(r, back);
}

#[test]
fn test_numer_denom() {
    let r = small(3, 7);
    assert_eq!(r.numer(), BigInt::from(3));
    assert_eq!(r.denom(), BigInt::from(7));
}

#[test]
fn test_is_integer() {
    assert!(fr(5).is_integer());
    assert!(!small(5, 3).is_integer());
}

#[test]
fn test_display() {
    assert_eq!(format!("{}", fr(5)), "5");
    assert_eq!(format!("{}", small(3, 7)), "3/7");
    assert_eq!(format!("{}", small(-1, 2)), "-1/2");
}

#[test]
fn test_max_min() {
    let a = small(1, 3);
    let b = small(1, 2);
    assert_eq!(a.clone().max(b.clone()), b);
    assert_eq!(a.clone().min(b.clone()), a);
}

// -- Regression tests: i64::MIN must never be pre-corrupted by
//    `saturating_abs` before reaching `gcd_i64` (which already handles
//    it exactly via `unsigned_abs`). See audit finding on
//    `mul_small`/`new_small`.

#[test]
fn test_new_small_i64_min_odd_denominator_stays_irreducible() {
    // gcd(2^63, 7) == 1: i64::MIN/7 is already in lowest terms and must
    // be returned unchanged, not silently reduced to an integer.
    let r = FastRational::new_small(i64::MIN, 7);
    assert_eq!(
        r,
        FastRational::Small {
            num: i64::MIN,
            den: 7
        }
    );
    // Round-trip through BigRational must agree exactly.
    let expected = BigRational::new(BigInt::from(i64::MIN), BigInt::from(7));
    assert_eq!(r.to_big_rational(), expected);
}

#[test]
fn test_new_small_i64_min_even_denominator_reduces_correctly() {
    // gcd(2^63, 2) == 2: must reduce to (MIN/2)/1, preserving the
    // Small invariant `gcd(|num|, den) == 1`.
    let r = FastRational::new_small(i64::MIN, 2);
    assert_eq!(
        r,
        FastRational::Small {
            num: i64::MIN / 2,
            den: 1
        }
    );
    let expected = BigRational::new(BigInt::from(i64::MIN), BigInt::from(2));
    assert_eq!(r.to_big_rational(), expected);
}

#[test]
fn test_mul_small_i64_min_by_small_fraction() {
    // Regression for the audit finding: mul_small(MIN, 1, 1, 7) used to
    // return -1317624576693539401 (an *integer*, silently wrong by a
    // factor of 1/7) because `saturating_abs(i64::MIN) == i64::MAX`
    // corrupted the cross-reduction gcd against a denominator of 7
    // (which happens to divide i64::MAX exactly).
    let a = FastRational::Small {
        num: i64::MIN,
        den: 1,
    };
    let b = FastRational::Small { num: 1, den: 7 };
    let result = &a * &b;

    let expected = BigRational::new(BigInt::from(i64::MIN), BigInt::from(7));
    assert_eq!(
        result.to_big_rational(),
        expected,
        "MIN * (1/7) must equal MIN/7 exactly, not truncate to an integer"
    );
    // The result must not be integral (MIN is not a multiple of 7).
    assert!(!result.is_integer());
}

#[test]
fn test_mul_small_i64_min_eq_hash_invariant_preserved() {
    // The lowest-terms invariant must hold after multiplication
    // involving i64::MIN, so Eq/Hash stay consistent with equal values
    // produced via a different path (Big).
    let a = FastRational::Small {
        num: i64::MIN,
        den: 1,
    };
    let b = FastRational::Small { num: 1, den: 7 };
    let small_result = &a * &b;

    let big_a = BigRational::from_integer(BigInt::from(i64::MIN));
    let big_b = BigRational::new(BigInt::one(), BigInt::from(7));
    let big_result = FastRational::from_big(big_a * big_b);

    assert_eq!(small_result, big_result);
    assert_eq!(hash_of(&small_result), hash_of(&big_result));
}

#[test]
fn test_from_str_radix() {
    use num_traits::Num;
    let r = FastRational::from_str_radix("3/7", 10);
    assert!(r.is_ok());
    assert_eq!(r.ok(), Some(small(3, 7)));

    let r2 = FastRational::from_str_radix("42", 10);
    assert!(r2.is_ok());
    assert_eq!(r2.ok(), Some(fr(42)));
}
