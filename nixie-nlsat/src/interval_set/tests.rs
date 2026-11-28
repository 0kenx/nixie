//! `tests`: tests for `interval_set`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(num_bigint::BigInt::from(n))
}

#[test]
fn test_interval_set_empty() {
    let set = IntervalSet::empty();
    assert!(set.is_empty());
    assert!(!set.contains(&rat(0)));
}

#[test]
fn test_interval_set_reals() {
    let set = IntervalSet::reals();
    assert!(!set.is_empty());
    assert!(set.is_reals());
    assert!(set.contains(&rat(-1000)));
    assert!(set.contains(&rat(0)));
    assert!(set.contains(&rat(1000)));
}

#[test]
fn test_interval_set_union() {
    let a = IntervalSet::from_interval(Interval::closed(rat(1), rat(3)));
    let b = IntervalSet::from_interval(Interval::closed(rat(5), rat(7)));
    let c = a.union(&b);

    assert_eq!(c.num_intervals(), 2);
    assert!(c.contains(&rat(2)));
    assert!(c.contains(&rat(6)));
    assert!(!c.contains(&rat(4)));
}

#[test]
fn test_interval_set_union_merge() {
    let a = IntervalSet::from_interval(Interval::closed(rat(1), rat(5)));
    let b = IntervalSet::from_interval(Interval::closed(rat(3), rat(7)));
    let c = a.union(&b);

    // Should merge into [1, 7]
    assert_eq!(c.num_intervals(), 1);
    assert!(c.contains(&rat(1)));
    assert!(c.contains(&rat(7)));
}

#[test]
fn test_interval_set_intersect() {
    let a = IntervalSet::from_interval(Interval::closed(rat(1), rat(5)));
    let b = IntervalSet::from_interval(Interval::closed(rat(3), rat(7)));
    let c = a.intersect(&b);

    // Should be [3, 5]
    assert_eq!(c.num_intervals(), 1);
    assert!(!c.contains(&rat(2)));
    assert!(c.contains(&rat(3)));
    assert!(c.contains(&rat(5)));
    assert!(!c.contains(&rat(6)));
}

#[test]
fn test_interval_set_complement() {
    let set = IntervalSet::from_interval(Interval::closed(rat(1), rat(5)));
    let comp = set.complement();

    // Complement should be (-∞, 1) ∪ (5, +∞)
    assert_eq!(comp.num_intervals(), 2);
    assert!(comp.contains(&rat(0)));
    assert!(!comp.contains(&rat(1)));
    assert!(!comp.contains(&rat(3)));
    assert!(!comp.contains(&rat(5)));
    assert!(comp.contains(&rat(6)));
}

#[test]
fn test_interval_set_sample() {
    let set = IntervalSet::from_interval(Interval::closed(rat(1), rat(5)));
    let sample = set.sample();
    assert!(sample.is_some());
    let s = sample.expect("test operation should succeed");
    assert!(set.contains(&s));
}

#[test]
fn test_interval_set_sign_set() {
    // Polynomial with roots at 1 and 3
    // Signs: (-∞, 1): +, (1, 3): -, (3, +∞): +
    let roots = vec![rat(1), rat(3)];
    let signs = vec![1, -1, 1];

    let positive_set = IntervalSet::sign_set(&roots, &signs, 1);
    assert!(positive_set.contains(&rat(0)));
    assert!(!positive_set.contains(&rat(2)));
    assert!(positive_set.contains(&rat(4)));

    let negative_set = IntervalSet::sign_set(&roots, &signs, -1);
    assert!(!negative_set.contains(&rat(0)));
    assert!(negative_set.contains(&rat(2)));
    assert!(!negative_set.contains(&rat(4)));

    let zero_set = IntervalSet::sign_set(&roots, &signs, 0);
    assert!(zero_set.contains(&rat(1)));
    assert!(zero_set.contains(&rat(3)));
    assert!(!zero_set.contains(&rat(2)));
}

#[test]
fn test_intersect_with_roots() {
    // Interval set [0, 10]
    let set = IntervalSet::from_interval(Interval::closed(rat(0), rat(10)));

    // Roots at -1, 2, 5, 12
    let roots = vec![rat(-1), rat(2), rat(5), rat(12)];

    let intersection = set.intersect_with_roots(&roots);

    // Should contain only the roots that are in [0, 10]
    assert!(!intersection.contains(&rat(-1))); // Outside
    assert!(intersection.contains(&rat(2))); // Inside
    assert!(intersection.contains(&rat(5))); // Inside
    assert!(!intersection.contains(&rat(12))); // Outside
    assert!(!intersection.contains(&rat(3))); // Not a root
}

#[test]
fn test_filter_by_sign() {
    // Interval set [0, 10]
    let set = IntervalSet::from_interval(Interval::closed(rat(0), rat(10)));

    // Polynomial with roots at 2 and 8
    // Signs: (-∞, 2): +, (2, 8): -, (8, +∞): +
    let roots = vec![rat(2), rat(8)];
    let signs = vec![1, -1, 1];

    // Filter for positive regions
    let positive = set.filter_by_sign(&roots, &signs, 1);
    assert!(positive.contains(&rat(1))); // [0, 2) ∩ [0, 10]
    assert!(!positive.contains(&rat(5))); // (2, 8) is negative
    assert!(positive.contains(&rat(9))); // (8, 10] ∩ [0, 10]

    // Filter for negative regions
    let negative = set.filter_by_sign(&roots, &signs, -1);
    assert!(!negative.contains(&rat(1)));
    assert!(negative.contains(&rat(5))); // (2, 8) ∩ [0, 10]
    assert!(!negative.contains(&rat(9)));
}

#[test]
fn test_complement_point_interval() {
    // Regression test: complement of complement should be identity for point intervals
    let point = IntervalSet::from_interval(Interval::closed(rat(5), rat(5)));
    let comp = point.complement();
    let double_comp = comp.complement();

    assert!(point.contains(&rat(5)));
    assert!(!comp.contains(&rat(5)));
    assert!(double_comp.contains(&rat(5)));

    // Check equality
    assert!(point.contains(&rat(5)) == double_comp.contains(&rat(5)));
    assert!(!point.contains(&rat(4)) && !double_comp.contains(&rat(4)));
    assert!(!point.contains(&rat(6)) && !double_comp.contains(&rat(6)));
}

#[test]
fn test_from_constraint() {
    // Polynomial with roots at 1 and 3
    // Signs: (-∞, 1): +, (1, 3): -, (3, +∞): +
    let roots = vec![rat(1), rat(3)];
    let signs = vec![1, -1, 1];

    // p = 0
    let eq = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Eq);
    assert!(eq.contains(&rat(1)));
    assert!(eq.contains(&rat(3)));
    assert!(!eq.contains(&rat(2)));

    // p < 0
    let lt = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Lt);
    assert!(!lt.contains(&rat(0)));
    assert!(!lt.contains(&rat(1)));
    assert!(lt.contains(&rat(2)));
    assert!(!lt.contains(&rat(3)));
    assert!(!lt.contains(&rat(4)));

    // p > 0
    let gt = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Gt);
    assert!(gt.contains(&rat(0)));
    assert!(!gt.contains(&rat(2)));
    assert!(gt.contains(&rat(4)));

    // p <= 0
    let le = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Le);
    assert!(!le.contains(&rat(0)));
    assert!(le.contains(&rat(1))); // Root included
    assert!(le.contains(&rat(2)));
    assert!(le.contains(&rat(3))); // Root included
    assert!(!le.contains(&rat(4)));

    // p >= 0
    let ge = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Ge);
    assert!(ge.contains(&rat(0)));
    assert!(ge.contains(&rat(1))); // Root included
    assert!(!ge.contains(&rat(2)));
    assert!(ge.contains(&rat(3))); // Root included
    assert!(ge.contains(&rat(4)));

    // p != 0
    let ne = IntervalSet::from_constraint(&roots, &signs, ConstraintKind::Ne);
    assert!(ne.contains(&rat(0)));
    assert!(!ne.contains(&rat(1))); // Root excluded
    assert!(ne.contains(&rat(2)));
    assert!(!ne.contains(&rat(3))); // Root excluded
    assert!(ne.contains(&rat(4)));
}

// Regression tests for `restrict_to_integers`: open bounds landing
// exactly on an integer must exclude that integer, and closed bounds
// must not admit integers outside the original range.
#[test]
fn test_restrict_to_integers_open_bounds_on_integer_endpoints() {
    // (1, 5) open on both ends, both endpoints are integers.
    let set = IntervalSet::from_interval(Interval::open(rat(1), rat(5)));
    let ints = set.restrict_to_integers();

    // 1 and 5 must be excluded (they were the open endpoints).
    assert!(!ints.contains(&rat(1)));
    assert!(!ints.contains(&rat(5)));
    // 2, 3, 4 must be included.
    assert!(ints.contains(&rat(2)));
    assert!(ints.contains(&rat(3)));
    assert!(ints.contains(&rat(4)));
    // Nothing outside [1, 5] should ever appear.
    assert!(!ints.contains(&rat(0)));
    assert!(!ints.contains(&rat(6)));
}

#[test]
fn test_restrict_to_integers_closed_bounds_on_integer_endpoints() {
    // [1, 5] closed on both ends.
    let set = IntervalSet::from_interval(Interval::closed(rat(1), rat(5)));
    let ints = set.restrict_to_integers();

    assert!(ints.contains(&rat(1)));
    assert!(ints.contains(&rat(5)));
    assert!(ints.contains(&rat(3)));
    assert!(!ints.contains(&rat(0)));
    assert!(!ints.contains(&rat(6)));
}

#[test]
fn test_restrict_to_integers_open_bounds_on_non_integer_endpoints() {
    // (1.5, 4.5) open; ceil/floor coincide with the naive formula here,
    // so this exercises the non-integer path stays correct too.
    let half = BigRational::new(num_bigint::BigInt::from(1), num_bigint::BigInt::from(2));
    let lo = rat(1) + half.clone();
    let hi = rat(4) + half;
    let set = IntervalSet::from_interval(Interval::open(lo, hi));
    let ints = set.restrict_to_integers();

    assert!(!ints.contains(&rat(1)));
    assert!(ints.contains(&rat(2)));
    assert!(ints.contains(&rat(3)));
    assert!(ints.contains(&rat(4)));
    assert!(!ints.contains(&rat(5)));
}

#[test]
fn test_restrict_to_integers_half_open_at_most_at_least() {
    // (-inf, 5) open upper bound at an integer: 5 excluded, 4 included.
    let below = IntervalSet::from_interval(Interval::less_than(rat(5)));
    let ints_below = below.restrict_to_integers();
    assert!(!ints_below.contains(&rat(5)));
    assert!(ints_below.contains(&rat(4)));

    // (1, +inf) open lower bound at an integer: 1 excluded, 2 included.
    let above = IntervalSet::from_interval(Interval::greater_than(rat(1)));
    let ints_above = above.restrict_to_integers();
    assert!(!ints_above.contains(&rat(1)));
    assert!(ints_above.contains(&rat(2)));
}

// Property-based tests using proptest
use proptest::prelude::*;

proptest! {
    /// Property: Union is commutative
    #[test]
    fn prop_union_commutative(a in -1000i64..1000, b in -1000i64..1000,
                               c in -1000i64..1000, d in -1000i64..1000) {
        let (lo_a, hi_a) = if a <= b { (a, b) } else { (b, a) };
        let (lo_c, hi_c) = if c <= d { (c, d) } else { (d, c) };

        let set1 = IntervalSet::from_interval(Interval::closed(rat(lo_a), rat(hi_a)));
        let set2 = IntervalSet::from_interval(Interval::closed(rat(lo_c), rat(hi_c)));

        let union1 = set1.union(&set2);
        let union2 = set2.union(&set1);

        // Check that both unions contain the same elements
        let mid_ab = (lo_a + hi_a) / 2;
        let mid_cd = (lo_c + hi_c) / 2;
        for x in [lo_a-1, lo_a, mid_ab, hi_a, lo_c-1, lo_c, mid_cd, hi_c, hi_c+1].iter() {
            prop_assert_eq!(union1.contains(&rat(*x)), union2.contains(&rat(*x)));
        }
    }

    /// Property: Intersection is commutative
    #[test]
    fn prop_intersect_commutative(a in -1000i64..1000, b in -1000i64..1000,
                                   c in -1000i64..1000, d in -1000i64..1000) {
        let (lo_a, hi_a) = if a <= b { (a, b) } else { (b, a) };
        let (lo_c, hi_c) = if c <= d { (c, d) } else { (d, c) };

        let set1 = IntervalSet::from_interval(Interval::closed(rat(lo_a), rat(hi_a)));
        let set2 = IntervalSet::from_interval(Interval::closed(rat(lo_c), rat(hi_c)));

        let inter1 = set1.intersect(&set2);
        let inter2 = set2.intersect(&set1);

        // Check that both intersections contain the same elements
        let mid_ab = (lo_a + hi_a) / 2;
        let mid_cd = (lo_c + hi_c) / 2;
        for x in [lo_a-1, lo_a, mid_ab, hi_a, lo_c-1, lo_c, mid_cd, hi_c, hi_c+1].iter() {
            prop_assert_eq!(inter1.contains(&rat(*x)), inter2.contains(&rat(*x)));
        }
    }

    /// Property: Complement of complement is identity
    #[test]
    fn prop_complement_involutive(a in -1000i64..1000, b in -1000i64..1000) {
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };

        let set = IntervalSet::from_interval(Interval::closed(rat(lo), rat(hi)));
        let double_complement = set.complement().complement();

        // Check points within and at boundaries
        let mid = (lo + hi) / 2;
        for x in [lo, mid, hi].iter() {
            prop_assert_eq!(set.contains(&rat(*x)), double_complement.contains(&rat(*x)),
                "Failed at x={}, set.contains={}, double_complement.contains={}",
                x, set.contains(&rat(*x)), double_complement.contains(&rat(*x)));
        }
    }

    /// Property: Union with empty set is identity
    #[test]
    fn prop_union_empty_identity(a in -1000i64..1000, b in -1000i64..1000) {
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };

        let set = IntervalSet::from_interval(Interval::closed(rat(lo), rat(hi)));
        let empty = IntervalSet::empty();
        let result = set.union(&empty);

        let mid = (lo + hi) / 2;
        for x in [lo, mid, hi].iter() {
            prop_assert_eq!(set.contains(&rat(*x)), result.contains(&rat(*x)));
        }
    }

    /// Property: Intersection with empty set is empty
    #[test]
    fn prop_intersect_empty(a in -1000i64..1000, b in -1000i64..1000) {
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };

        let set = IntervalSet::from_interval(Interval::closed(rat(lo), rat(hi)));
        let empty = IntervalSet::empty();
        let result = set.intersect(&empty);

        prop_assert!(result.is_empty());
    }

    /// Property: De Morgan's law for intersection
    #[test]
    fn prop_demorgan_intersect(a in -1000i64..1000, b in -1000i64..1000,
                                 c in -1000i64..1000, d in -1000i64..1000) {
        let (lo_a, hi_a) = if a <= b { (a, b) } else { (b, a) };
        let (lo_c, hi_c) = if c <= d { (c, d) } else { (d, c) };

        let set1 = IntervalSet::from_interval(Interval::closed(rat(lo_a), rat(hi_a)));
        let set2 = IntervalSet::from_interval(Interval::closed(rat(lo_c), rat(hi_c)));

        // complement(A ∩ B) = complement(A) ∪ complement(B)
        let left = set1.intersect(&set2).complement();
        let right = set1.complement().union(&set2.complement());

        // Check several points
        let mid_ab = (lo_a + hi_a) / 2;
        let mid_cd = (lo_c + hi_c) / 2;
        for x in [lo_a-1, lo_a, mid_ab, hi_a, lo_c-1, lo_c, mid_cd, hi_c, hi_c+1].iter() {
            prop_assert_eq!(left.contains(&rat(*x)), right.contains(&rat(*x)));
        }
    }

    /// Property: Intersection is subset of both operands
    #[test]
    fn prop_intersect_subset(a in -1000i64..1000, b in -1000i64..1000,
                              c in -1000i64..1000, d in -1000i64..1000,
                              x in -2000i64..2000) {
        let (lo_a, hi_a) = if a <= b { (a, b) } else { (b, a) };
        let (lo_c, hi_c) = if c <= d { (c, d) } else { (d, c) };

        let set1 = IntervalSet::from_interval(Interval::closed(rat(lo_a), rat(hi_a)));
        let set2 = IntervalSet::from_interval(Interval::closed(rat(lo_c), rat(hi_c)));
        let inter = set1.intersect(&set2);

        let point = rat(x);
        // If x is in intersection, it must be in both sets
        if inter.contains(&point) {
            prop_assert!(set1.contains(&point));
            prop_assert!(set2.contains(&point));
        }
    }

    /// Property: Union contains both operands
    #[test]
    fn prop_union_superset(a in -1000i64..1000, b in -1000i64..1000,
                            c in -1000i64..1000, d in -1000i64..1000,
                            x in -2000i64..2000) {
        let (lo_a, hi_a) = if a <= b { (a, b) } else { (b, a) };
        let (lo_c, hi_c) = if c <= d { (c, d) } else { (d, c) };

        let set1 = IntervalSet::from_interval(Interval::closed(rat(lo_a), rat(hi_a)));
        let set2 = IntervalSet::from_interval(Interval::closed(rat(lo_c), rat(hi_c)));
        let union = set1.union(&set2);

        let point = rat(x);
        // If x is in either set, it must be in union
        if set1.contains(&point) || set2.contains(&point) {
            prop_assert!(union.contains(&point));
        }
    }
}
