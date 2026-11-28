//! `tests`: tests for `interval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_interval_empty() {
    let i = Interval::empty();
    assert!(i.is_empty());
    assert!(!i.contains(&rat(0)));
}

#[test]
fn test_interval_point() {
    let i = Interval::point(rat(5));
    assert!(i.is_point());
    assert!(i.contains(&rat(5)));
    assert!(!i.contains(&rat(4)));
    assert!(i.is_positive());
}

#[test]
fn test_interval_closed() {
    let i = Interval::closed(rat(1), rat(5));
    assert!(i.contains(&rat(1)));
    assert!(i.contains(&rat(3)));
    assert!(i.contains(&rat(5)));
    assert!(!i.contains(&rat(0)));
    assert!(!i.contains(&rat(6)));
}

#[test]
fn test_interval_open() {
    let i = Interval::open(rat(1), rat(5));
    assert!(!i.contains(&rat(1)));
    assert!(i.contains(&rat(3)));
    assert!(!i.contains(&rat(5)));
}

#[test]
fn test_interval_add() {
    let a = Interval::closed(rat(1), rat(3));
    let b = Interval::closed(rat(2), rat(4));
    let c = Interval::add(&a, &b);
    assert!(c.contains(&rat(3)));
    assert!(c.contains(&rat(7)));
    assert!(!c.contains(&rat(2)));
    assert!(!c.contains(&rat(8)));
}

#[test]
fn test_interval_mul() {
    let a = Interval::closed(rat(2), rat(3));
    let b = Interval::closed(rat(4), rat(5));
    let c = Interval::mul(&a, &b);
    // [2,3] * [4,5] = [8, 15]
    assert!(c.contains(&rat(8)));
    assert!(c.contains(&rat(15)));
    assert!(!c.contains(&rat(7)));
    assert!(!c.contains(&rat(16)));
}

#[test]
fn test_interval_mul_mixed_signs() {
    let a = Interval::closed(rat(-2), rat(3));
    let b = Interval::closed(rat(-1), rat(2));
    let c = Interval::mul(&a, &b);
    // Products are: -2*-1=2, -2*2=-4, 3*-1=-3, 3*2=6
    // So result is [-4, 6]
    assert!(c.contains(&rat(-4)));
    assert!(c.contains(&rat(6)));
    assert!(c.contains(&rat(0)));
    assert!(!c.contains(&rat(-5)));
    assert!(!c.contains(&rat(7)));
}

#[test]
fn test_interval_negate() {
    let a = Interval::closed(rat(1), rat(5));
    let b = a.negate();
    assert!(b.contains(&rat(-5)));
    assert!(b.contains(&rat(-1)));
    assert!(!b.contains(&rat(0)));
}

#[test]
fn test_interval_intersect() {
    let a = Interval::closed(rat(1), rat(5));
    let b = Interval::closed(rat(3), rat(7));
    let c = a.intersect(&b);
    // [1,5] ∩ [3,7] = [3,5]
    assert!(c.contains(&rat(3)));
    assert!(c.contains(&rat(5)));
    assert!(!c.contains(&rat(2)));
    assert!(!c.contains(&rat(6)));
}

#[test]
fn test_interval_pow_even() {
    let a = Interval::closed(rat(-2), rat(3));
    let b = a.pow(2);
    // [-2,3]^2 = [0, 9]
    assert!(b.contains(&rat(0)));
    assert!(b.contains(&rat(9)));
    assert!(!b.contains(&rat(-1)));
    assert!(!b.contains(&rat(10)));
}

#[test]
fn test_interval_pow_odd() {
    let a = Interval::closed(rat(-2), rat(3));
    let b = a.pow(3);
    // [-2,3]^3 = [-8, 27]
    assert!(b.contains(&rat(-8)));
    assert!(b.contains(&rat(27)));
    assert!(!b.contains(&rat(-9)));
    assert!(!b.contains(&rat(28)));
}

#[test]
fn test_interval_sign() {
    assert_eq!(Interval::closed(rat(1), rat(5)).sign(), Some(1));
    assert_eq!(Interval::closed(rat(-5), rat(-1)).sign(), Some(-1));
    assert_eq!(Interval::closed(rat(-1), rat(1)).sign(), None);
    assert_eq!(Interval::point(rat(0)).sign(), Some(0));
}

#[test]
fn test_interval_unbounded() {
    let a = Interval::at_least(rat(0));
    assert!(a.is_non_negative());
    assert!(a.contains(&rat(0)));
    assert!(a.contains(&rat(1000)));
    assert!(!a.contains(&rat(-1)));

    let b = Interval::less_than(rat(0));
    assert!(b.is_negative());
    assert!(!b.contains(&rat(0)));
    assert!(b.contains(&rat(-1)));
}

#[test]
fn test_interval_midpoint() {
    let i = Interval::closed(rat(2), rat(8));
    assert_eq!(i.midpoint(), Some(rat(5)));
}

#[test]
fn test_interval_div() {
    // [4, 12] / [2, 3] = [4/3, 6]
    let a = Interval::closed(rat(4), rat(12));
    let b = Interval::closed(rat(2), rat(3));
    let c = Interval::div(&a, &b).expect("Division should succeed");
    // 4/3 ≈ 1.333..., 12/2 = 6
    assert!(c.contains(&BigRational::new(BigInt::from(4), BigInt::from(3))));
    assert!(c.contains(&rat(6)));
}

#[test]
fn test_interval_div_by_zero() {
    // Division by interval containing zero should return None
    let a = Interval::closed(rat(1), rat(2));
    let b = Interval::closed(rat(-1), rat(1)); // Contains zero
    assert!(Interval::div(&a, &b).is_none());
}

#[test]
fn test_interval_div_positive() {
    // [6, 12] / [2, 3] = [2, 6]
    let a = Interval::closed(rat(6), rat(12));
    let b = Interval::closed(rat(2), rat(3));
    let c = Interval::div(&a, &b).expect("Division should succeed");
    assert!(c.contains(&rat(2)));
    assert!(c.contains(&rat(6)));
}

#[test]
fn test_interval_hull() {
    let a = Interval::closed(rat(1), rat(3));
    let b = Interval::closed(rat(5), rat(7));
    let hull = a.hull(&b);
    // Hull should be [1, 7]
    assert_eq!(hull.lo, Bound::Finite(rat(1)));
    assert_eq!(hull.hi, Bound::Finite(rat(7)));
    assert!(hull.contains(&rat(1)));
    assert!(hull.contains(&rat(4)));
    assert!(hull.contains(&rat(7)));
}

#[test]
fn test_interval_tighten_lower() {
    let i = Interval::closed(rat(1), rat(10));
    let tightened = i.tighten_lower(Bound::Finite(rat(5)), false);
    // Should become [5, 10]
    assert_eq!(tightened.lo, Bound::Finite(rat(5)));
    assert_eq!(tightened.hi, Bound::Finite(rat(10)));
    assert!(!tightened.contains(&rat(4)));
    assert!(tightened.contains(&rat(5)));
}

#[test]
fn test_interval_tighten_upper() {
    let i = Interval::closed(rat(1), rat(10));
    let tightened = i.tighten_upper(Bound::Finite(rat(6)), false);
    // Should become [1, 6]
    assert_eq!(tightened.lo, Bound::Finite(rat(1)));
    assert_eq!(tightened.hi, Bound::Finite(rat(6)));
    assert!(tightened.contains(&rat(6)));
    assert!(!tightened.contains(&rat(7)));
}

#[test]
fn test_interval_propagate_add() {
    // x + y = result, x = [1, 2], result = [5, 8]
    // Then y = result - x = [5, 8] - [1, 2] = [3, 7]
    let x = Interval::closed(rat(1), rat(2));
    let result = Interval::closed(rat(5), rat(8));
    let y = Interval::propagate_add(&x, &result);
    assert!(y.contains(&rat(3)));
    assert!(y.contains(&rat(7)));
    assert!(!y.contains(&rat(2)));
    assert!(!y.contains(&rat(8)));
}

#[test]
fn test_interval_propagate_sub() {
    // x - y = result, x = [10, 15], result = [2, 5]
    // Then y = x - result = [10, 15] - [2, 5] = [5, 13]
    let x = Interval::closed(rat(10), rat(15));
    let result = Interval::closed(rat(2), rat(5));
    let y = Interval::propagate_sub_left(&x, &result);
    assert!(y.contains(&rat(5)));
    assert!(y.contains(&rat(13)));
}

#[test]
fn test_interval_propagate_mul() {
    // x * y = result, x = [2, 3], result = [10, 18]
    // Then y = result / x = [10, 18] / [2, 3]
    let x = Interval::closed(rat(2), rat(3));
    let result = Interval::closed(rat(10), rat(18));
    let y = Interval::propagate_mul(&x, &result).expect("Propagation should succeed");
    // y should be roughly [10/3, 9] = [3.33..., 9]
    assert!(y.contains(&rat(5)));
}

#[test]
fn test_interval_is_subset_of() {
    let a = Interval::closed(rat(2), rat(5));
    let b = Interval::closed(rat(1), rat(10));
    assert!(a.is_subset_of(&b));
    assert!(!b.is_subset_of(&a));

    let c = Interval::closed(rat(1), rat(10));
    assert!(c.is_subset_of(&c));
}

#[test]
fn test_interval_overlaps() {
    let a = Interval::closed(rat(1), rat(5));
    let b = Interval::closed(rat(3), rat(7));
    assert!(a.overlaps(&b));
    assert!(b.overlaps(&a));

    let c = Interval::closed(rat(10), rat(15));
    assert!(!a.overlaps(&c));
}

#[test]
fn test_interval_widen() {
    let i = Interval::closed(rat(5), rat(10));
    let widened = i.widen(&rat(2));
    // Should become [3, 12]
    assert_eq!(widened.lo, Bound::Finite(rat(3)));
    assert_eq!(widened.hi, Bound::Finite(rat(12)));
    assert!(widened.contains(&rat(3)));
    assert!(widened.contains(&rat(12)));
    assert!(!widened.contains(&rat(2)));
    assert!(!widened.contains(&rat(13)));
}
