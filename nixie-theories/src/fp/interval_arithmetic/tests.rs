//! `tests`: tests for `interval_arithmetic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_interval_creation() {
    let a = FpValue::from_f32(1.0);
    let b = FpValue::from_f32(2.0);
    let interval = FpInterval::new(a, b);

    assert!(!interval.is_empty());
    assert!(!interval.is_point());
}

#[test]
fn test_point_interval() {
    let val = FpValue::from_f32(1.5);
    let interval = FpInterval::point(val);

    assert!(interval.is_point());
    assert!(interval.contains(&val));
}

#[test]
fn test_empty_interval() {
    let interval = FpInterval::empty(FpFormat::FLOAT32);
    assert!(interval.is_empty());
}

#[test]
fn test_unbounded_interval() {
    let interval = FpInterval::unbounded(FpFormat::FLOAT32);
    assert!(!interval.is_empty());

    let val = FpValue::from_f32(42.0);
    assert!(interval.contains(&val));
}

#[test]
fn test_contains() {
    let a = FpValue::from_f32(1.0);
    let b = FpValue::from_f32(3.0);
    let interval = FpInterval::new(a, b);

    assert!(interval.contains(&FpValue::from_f32(2.0)));
    assert!(interval.contains(&FpValue::from_f32(1.0)));
    assert!(interval.contains(&FpValue::from_f32(3.0)));
    assert!(!interval.contains(&FpValue::from_f32(0.5)));
    assert!(!interval.contains(&FpValue::from_f32(3.5)));
}

#[test]
fn test_interval_addition() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(2.0));
    let b = FpInterval::new(FpValue::from_f32(3.0), FpValue::from_f32(4.0));

    let result = engine.add(&a, &b);

    // [1,2] + [3,4] = [4,6]
    assert!(result.contains(&FpValue::from_f32(4.0)));
    assert!(result.contains(&FpValue::from_f32(6.0)));
    assert!(result.contains(&FpValue::from_f32(5.0)));
}

#[test]
fn test_interval_subtraction() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(5.0), FpValue::from_f32(7.0));
    let b = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(3.0));

    let result = engine.sub(&a, &b);

    // [5,7] - [2,3] = [2,5]
    assert!(result.contains(&FpValue::from_f32(2.0)));
    assert!(result.contains(&FpValue::from_f32(5.0)));
    assert!(result.contains(&FpValue::from_f32(3.5)));
}

#[test]
fn test_interval_multiplication() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(3.0));
    let b = FpInterval::new(FpValue::from_f32(4.0), FpValue::from_f32(5.0));

    let result = engine.mul(&a, &b);

    // [2,3] * [4,5] = [8,15]
    assert!(result.contains(&FpValue::from_f32(8.0)));
    assert!(result.contains(&FpValue::from_f32(15.0)));
}

#[test]
fn test_interval_division() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(6.0), FpValue::from_f32(12.0));
    let b = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(3.0));

    let result = engine.div(&a, &b);

    // [6,12] / [2,3] = [2,6]
    assert!(result.contains(&FpValue::from_f32(2.0)));
    assert!(result.contains(&FpValue::from_f32(6.0)));
}

#[test]
fn test_interval_sqrt() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(4.0));
    let result = engine.sqrt(&a);

    // sqrt([1,4]) ⊇ [1,2]
    assert!(result.contains(&FpValue::from_f32(1.0)));
    assert!(result.contains(&FpValue::from_f32(2.0)));
}

#[test]
fn test_interval_abs() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(-2.0), FpValue::from_f32(3.0));
    let result = engine.abs(&a);

    // abs([-2,3]) = [0,3]
    assert!(result.contains(&FpValue::from_f32(0.0)));
    assert!(result.contains(&FpValue::from_f32(3.0)));
}

#[test]
fn test_interval_negation() {
    let engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(3.0));
    let result = engine.neg(&a);

    // -[1,3] = [-3,-1]
    assert!(result.contains(&FpValue::from_f32(-1.0)));
    assert!(result.contains(&FpValue::from_f32(-3.0)));
    assert!(result.contains(&FpValue::from_f32(-2.0)));
}

#[test]
fn test_interval_intersection() {
    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(5.0));
    let b = FpInterval::new(FpValue::from_f32(3.0), FpValue::from_f32(7.0));

    let result = a.intersection(&b);

    // [1,5] ∩ [3,7] = [3,5]
    assert!(result.contains(&FpValue::from_f32(3.0)));
    assert!(result.contains(&FpValue::from_f32(5.0)));
    assert!(result.contains(&FpValue::from_f32(4.0)));
    assert!(!result.contains(&FpValue::from_f32(2.0)));
    assert!(!result.contains(&FpValue::from_f32(6.0)));
}

#[test]
fn test_interval_hull() {
    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(3.0));
    let b = FpInterval::new(FpValue::from_f32(5.0), FpValue::from_f32(7.0));

    let result = a.hull(&b);

    // [1,3] ∪ [5,7] = [1,7]
    assert!(result.contains(&FpValue::from_f32(1.0)));
    assert!(result.contains(&FpValue::from_f32(7.0)));
    assert!(result.contains(&FpValue::from_f32(4.0))); // Gap is included
}

#[test]
fn test_interval_overlaps() {
    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(5.0));
    let b = FpInterval::new(FpValue::from_f32(3.0), FpValue::from_f32(7.0));
    let c = FpInterval::new(FpValue::from_f32(6.0), FpValue::from_f32(8.0));

    assert!(a.overlaps(&b));
    assert!(!a.overlaps(&c));
}

#[test]
fn test_interval_width() {
    let interval = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(4.0));
    let width = interval.width();

    // Width should be approximately 3.0
    let width_f32 = width.to_f32();
    assert!(width_f32.is_some());
    let w = width_f32.unwrap_or(0.0);
    assert!((w - 3.0).abs() < 0.01);
}

#[test]
fn test_interval_midpoint() {
    let interval = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(6.0));
    let mid = interval.midpoint();

    // Midpoint should be 4.0
    assert_eq!(mid.to_f32(), Some(4.0));
}

#[test]
fn test_interval_split() {
    let interval = FpInterval::new(FpValue::from_f32(0.0), FpValue::from_f32(4.0));
    let (left, right) = interval.split();

    assert!(left.contains(&FpValue::from_f32(1.0)));
    assert!(right.contains(&FpValue::from_f32(3.0)));
}

#[test]
fn test_interval_min_max() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(5.0));
    let b = FpInterval::new(FpValue::from_f32(3.0), FpValue::from_f32(7.0));

    let min_result = engine.min(&a, &b);
    let max_result = engine.max(&a, &b);

    assert!(min_result.contains(&FpValue::from_f32(1.0)));
    assert!(max_result.contains(&FpValue::from_f32(7.0)));
}

#[test]
fn test_interval_powi_even() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(-2.0), FpValue::from_f32(3.0));
    let result = engine.powi(&a, 2);

    // [-2,3]^2 = [0,9]
    assert!(result.contains(&FpValue::from_f32(0.0)));
    assert!(result.contains(&FpValue::from_f32(9.0)));
}

#[test]
fn test_interval_powi_odd() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(2.0));
    let result = engine.powi(&a, 3);

    // [1,2]^3 = [1,8]
    assert!(result.contains(&FpValue::from_f32(1.0)));
    assert!(result.contains(&FpValue::from_f32(8.0)));
}

#[test]
fn test_interval_powi_extreme_negative_exponent_terminates() {
    // `powi(a, i32::MIN)` used to compute `-n` to get the positive
    // exponent. `-i32::MIN` overflows: in release builds (overflow checks
    // off) it wraps back to `i32::MIN`, so the negative branch called
    // itself with the same argument forever. Returning at all is the
    // assertion; the thread has a deliberately small stack so an
    // unbounded recursion would show up as an abort, not a slow test.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut engine = IntervalEngine::new();

            let two = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(2.0));
            // 2^(2^31) overflows to +inf, so 1/that is 0.
            let result = engine.powi(&two, i32::MIN);
            assert!(!result.is_empty());

            let one = FpInterval::one(FpFormat::FLOAT32);
            // 1^(2^31) == 1, so the reciprocal is 1 as well.
            let unit = engine.powi(&one, i32::MIN);
            assert!(unit.contains(&FpValue::from_f32(1.0)));

            let minus_one = FpInterval::new(FpValue::from_f32(-1.0), FpValue::from_f32(-1.0));
            // |i32::MIN| is even, so the sign cancels: (-1)^(2^31) == 1.
            let alternating = engine.powi(&minus_one, i32::MIN);
            assert!(alternating.contains(&FpValue::from_f32(1.0)));
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("powi(_, i32::MIN) must terminate instead of recursing forever");
}

#[test]
fn test_interval_powi_negative_exponent_matches_reciprocal() {
    // Semantic pin for the rewritten negative branch: a^-n == 1 / a^n.
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(2.0));
    let negative = engine.powi(&a, -3);

    let positive = engine.powi(&a, 3);
    let one = FpInterval::one(a.format);
    let expected = engine.div(&one, &positive);

    assert_eq!(negative.lower, expected.lower);
    assert_eq!(negative.upper, expected.upper);
}

#[test]
fn test_interval_reciprocal() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(4.0));
    let result = engine.recip(&a);

    // 1/[2,4] = [0.25, 0.5]
    assert!(result.contains(&FpValue::from_f32(0.25)));
    assert!(result.contains(&FpValue::from_f32(0.5)));
}

#[test]
fn test_disjoint_intervals() {
    let engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(3.0));
    let b = FpInterval::new(FpValue::from_f32(5.0), FpValue::from_f32(7.0));
    let c = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(6.0));

    assert!(engine.disjoint(&a, &b));
    assert!(!engine.disjoint(&a, &c));
}

#[test]
fn test_error_bounds() {
    let mut bounds = ErrorBounds::new(FpFormat::FLOAT32);
    let mut engine = IntervalEngine::new();

    let interval = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(1.1));
    bounds.update(&interval, &mut engine);

    assert!(bounds.operations > 0);
}

#[test]
fn test_division_by_zero_interval() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(2.0));
    let b = FpInterval::new(FpValue::from_f32(-1.0), FpValue::from_f32(1.0)); // Contains zero

    let result = engine.div(&a, &b);

    // Result should be unbounded
    assert!(result.lower.is_infinite() || result.upper.is_infinite());
}

#[test]
fn test_subset_relation() {
    let a = FpInterval::new(FpValue::from_f32(2.0), FpValue::from_f32(3.0));
    let b = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(5.0));

    assert!(a.is_subset_of(&b));
    assert!(!b.is_subset_of(&a));
}

#[test]
fn test_comparison_refinement() {
    let mut engine = IntervalEngine::new();

    let a = FpInterval::new(FpValue::from_f32(1.0), FpValue::from_f32(10.0));
    let b = FpInterval::new(FpValue::from_f32(5.0), FpValue::from_f32(15.0));

    let (refined_a, refined_b) = engine.refine_comparison(&a, &b, ComparisonOp::Lt);

    // After refinement, a should be less than b
    assert!(refined_a.upper.to_f32().unwrap_or(0.0) <= refined_b.upper.to_f32().unwrap_or(0.0));
}
