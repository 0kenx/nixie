//! `tests`: tests for `fp_interval_prop`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_fp_interval_point() {
    let interval = FpInterval::point(2.75);
    assert_eq!(interval.low, 2.75);
    assert_eq!(interval.high, 2.75);
    assert!(interval.is_point());
    assert!(!interval.is_empty());
}

#[test]
fn test_fp_interval_new() {
    let interval = FpInterval::new(1.0, 5.0);
    assert_eq!(interval.low, 1.0);
    assert_eq!(interval.high, 5.0);
    assert!(!interval.is_point());
}

#[test]
fn test_fp_interval_full() {
    let interval = FpInterval::full();
    assert!(interval.low.is_infinite() && interval.low.is_sign_negative());
    assert!(interval.high.is_infinite() && interval.high.is_sign_positive());
    assert!(interval.may_be_nan);
}

#[test]
fn test_fp_interval_empty() {
    let interval = FpInterval::new(5.0, 1.0); // low > high
    assert!(interval.is_empty());
}

#[test]
fn test_fp_interval_intersect() {
    let i1 = FpInterval::new(0.0, 10.0);
    let i2 = FpInterval::new(5.0, 15.0);

    let intersection = i1.intersect(&i2);
    assert_eq!(intersection.low, 5.0);
    assert_eq!(intersection.high, 10.0);
}

#[test]
fn test_fp_interval_add() {
    let i1 = FpInterval::new(1.0, 2.0);
    let i2 = FpInterval::new(3.0, 4.0);

    let sum = i1.add(&i2);
    assert_eq!(sum.low, 4.0);
    assert_eq!(sum.high, 6.0);
}

#[test]
fn test_fp_interval_mul() {
    let i1 = FpInterval::new(2.0, 3.0);
    let i2 = FpInterval::new(4.0, 5.0);

    let product = i1.mul(&i2);
    assert!(product.low >= 8.0);
    assert!(product.high <= 15.0);
}

#[test]
fn test_fp_interval_neg() {
    let interval = FpInterval::new(1.0, 5.0);
    let negated = interval.neg();

    assert_eq!(negated.low, -5.0);
    assert_eq!(negated.high, -1.0);
}

#[test]
fn test_fp_interval_propagator_creation() {
    let prop = FpIntervalPropagator::new();
    assert_eq!(prop.stats().propagations, 0);
    assert_eq!(prop.current_rounding, RoundingMode::RNE);
}

#[test]
fn test_fp_propagator_set_interval() {
    let mut prop = FpIntervalPropagator::new();

    let term = TermId::new(1);
    let interval = FpInterval::new(1.0, 5.0);

    prop.set_interval(term, interval.clone());

    assert_eq!(prop.get_interval(term), interval);
}

#[test]
fn test_fp_propagator_refine() {
    let mut prop = FpIntervalPropagator::new();

    let term = TermId::new(1);
    prop.set_interval(term, FpInterval::new(0.0, 10.0));

    // Refine to [2.0, 5.0]
    prop.refine_interval(term, FpInterval::new(2.0, 5.0));

    let refined = prop.get_interval(term);
    assert_eq!(refined.low, 2.0);
    assert_eq!(refined.high, 5.0);
    assert_eq!(prop.stats().refinements, 1);
}

#[test]
fn test_fp_propagator_add() {
    let mut prop = FpIntervalPropagator::new();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    prop.set_interval(x, FpInterval::new(1.0, 2.0));
    prop.set_interval(y, FpInterval::new(3.0, 4.0));

    prop.propagate_add(x, y, z);

    let interval_z = prop.get_interval(z);
    assert_eq!(interval_z.low, 4.0);
    assert_eq!(interval_z.high, 6.0);
    assert_eq!(prop.stats().propagations, 1);
}

#[test]
fn test_fp_propagator_mul() {
    let mut prop = FpIntervalPropagator::new();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    prop.set_interval(x, FpInterval::new(2.0, 3.0));
    prop.set_interval(y, FpInterval::new(4.0, 5.0));

    prop.propagate_mul(x, y, z);

    let interval_z = prop.get_interval(z);
    assert!(interval_z.low >= 8.0);
    assert!(interval_z.high <= 15.0);
}

#[test]
fn test_fp_conflict_detection() {
    let mut prop = FpIntervalPropagator::new();

    let term = TermId::new(1);
    prop.set_interval(term, FpInterval::new(5.0, 1.0)); // Empty

    assert!(prop.has_conflict());
    assert_eq!(prop.stats().conflicts, 1);
}

#[test]
fn test_rounding_mode_setting() {
    let mut prop = FpIntervalPropagator::new();

    prop.set_rounding_mode(RoundingMode::RTP);
    assert_eq!(prop.current_rounding, RoundingMode::RTP);

    prop.set_rounding_mode(RoundingMode::RTN);
    assert_eq!(prop.current_rounding, RoundingMode::RTN);
}

#[test]
fn test_fp_propagator_clear() {
    let mut prop = FpIntervalPropagator::new();

    prop.set_interval(TermId::new(1), FpInterval::point(core::f64::consts::PI));
    assert!(!prop.intervals.is_empty());

    prop.clear();
    assert!(prop.intervals.is_empty());
}

#[test]
fn test_stats_reset() {
    let mut prop = FpIntervalPropagator::new();

    prop.stats.propagations = 100;
    prop.stats.refinements = 50;

    prop.reset_stats();

    assert_eq!(prop.stats().propagations, 0);
    assert_eq!(prop.stats().refinements, 0);
}
