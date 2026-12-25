use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Widened, for the arithmetic of the checks themselves: `floor + frac` as a
/// 64-bit addition overflows on exactly the values under test.
fn big(r: Rational64) -> BigRational {
    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
}

const MAX: i64 = i64::MAX;
const MIN: i64 = i64::MIN;

fn half(n: i64, d: i64) -> Rational64 {
    Rational64::new(n, d)
}

#[test]
fn the_values_the_dependency_overflows_on_round_by_hand() {
    // -MAX/3 = -3074457345618258602.33...
    let v = half(-MAX, 3);
    assert_eq!(floor_i64(v), -3_074_457_345_618_258_603);
    assert_eq!(ceil_i64(v), -3_074_457_345_618_258_602);
    // MAX/2 = 4611686018427387903.5
    let v = half(MAX, 2);
    assert_eq!(floor_i64(v), 4_611_686_018_427_387_903);
    assert_eq!(ceil_i64(v), 4_611_686_018_427_387_904);
    assert_eq!(round_i64(v), 4_611_686_018_427_387_904);
    // The extremes themselves, and MIN/3 = -3074457345618258602.67...
    assert_eq!(floor_i64(half(MIN, 1)), MIN);
    assert_eq!(ceil_i64(half(MAX, 1)), MAX);
    assert_eq!(floor_i64(half(MIN, 3)), -3_074_457_345_618_258_603);
    assert_eq!(ceil_i64(half(MIN, 3)), -3_074_457_345_618_258_602);
}

#[test]
fn the_fractional_part_is_the_remainder_and_completes_the_floor() {
    for (n, d) in [
        (-MAX, 3),
        (MAX, 2),
        (MIN, 3),
        (MIN, 1),
        (7, 3),
        (-7, 3),
        (0, 5),
    ] {
        let v = half(n, d);
        let f = frac(v);
        assert!(
            f >= Rational64::zero() && f < Rational64::one(),
            "{n}/{d}: {f}"
        );
        assert_eq!(big(floor(v)) + big(f), big(v), "{n}/{d}");
    }
    assert_eq!(frac(half(MIN, 3)), half(1, 3));
    assert_eq!(frac(half(-7, 3)), half(2, 3));
    assert_eq!(frac(half(7, 3)), half(1, 3));
}

#[test]
fn round_keeps_the_dependency_rule_half_away_from_zero() {
    for (v, want) in [
        (half(5, 2), 3),
        (half(-5, 2), -3),
        (half(12, 5), 2),
        (half(-12, 5), -2),
        (half(13, 5), 3),
        (half(-13, 5), -3),
        (half(MAX, 1), MAX),
        (half(MIN, 1), MIN),
    ] {
        assert_eq!(round_i64(v), want, "{v}");
    }
}

#[test]
fn it_agrees_with_the_dependency_where_the_dependency_is_safe() {
    for n in -60..=60 {
        for d in 1..=12 {
            let v = half(n, d);
            assert_eq!(floor(v), v.floor(), "{v}");
            assert_eq!(ceil(v), v.ceil(), "{v}");
            assert_eq!(round(v), v.round(), "{v}");
        }
    }
}

#[test]
fn a_negative_denominator_is_normalized_and_the_one_unrepresentable_part_clamps() {
    // Only `new_raw` makes these; the helpers take them as the value they denote.
    let v = Rational64::new_raw(3, -2);
    assert_eq!(floor_i64(v), -2);
    assert_eq!(ceil_i64(v), -1);
    assert_eq!(frac(v), half(1, 2));
    // A magnitude of 2^63 has no integer part in range: it clamps, never wraps.
    let v = Rational64::new_raw(MIN, -1);
    assert_eq!(floor_i64(v), MAX);
    assert_eq!(ceil_i64(v), MAX);
}

#[test]
#[should_panic(expected = "attempt to subtract with overflow")]
fn the_dependency_itself_overflows_there() {
    // The reason this module exists (rust-num/num-rational#143): the check
    // is on in every build of this tree (ADR 0032), so this is the panic a
    // library solver reached from a two-atom goal.
    let _ = half(-MAX, 3).floor();
}
