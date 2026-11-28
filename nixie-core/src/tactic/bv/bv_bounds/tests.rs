//! `tests`: tests for `bv_bounds`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_interval_creation() {
    let interval = Interval::new(0, 10, 8);

    assert_eq!(interval.lower, 0);
    assert_eq!(interval.upper, 10);
    assert_eq!(interval.width, 8);
}

#[test]
fn test_interval_full() {
    let interval = Interval::full(8);

    assert_eq!(interval.lower, 0);
    assert_eq!(interval.upper, 255);
}

#[test]
fn test_interval_point() {
    let interval = Interval::point(42, 8);

    assert!(interval.is_point());
    assert_eq!(interval.lower, 42);
    assert_eq!(interval.upper, 42);
}

#[test]
fn test_interval_contains() {
    let interval = Interval::new(10, 20, 8);

    assert!(interval.contains(15));
    assert!(!interval.contains(5));
    assert!(!interval.contains(25));
}

#[test]
fn test_interval_intersect() {
    let i1 = Interval::new(0, 20, 8);
    let i2 = Interval::new(10, 30, 8);

    let result = i1.intersect(&i2);

    assert!(result.is_some());
    let interval = result.expect("test operation should succeed");
    assert_eq!(interval.lower, 10);
    assert_eq!(interval.upper, 20);
}

#[test]
fn test_interval_intersect_empty() {
    let i1 = Interval::new(0, 10, 8);
    let i2 = Interval::new(20, 30, 8);

    let result = i1.intersect(&i2);

    assert!(result.is_none());
}

#[test]
fn test_interval_add() {
    let i1 = Interval::new(1, 2, 8);
    let i2 = Interval::new(3, 4, 8);

    let result = i1.add(&i2);

    // Lower: 1 + 3 = 4, Upper: 2 + 4 = 6
    assert_eq!(result.lower, 4);
    assert_eq!(result.upper, 6);
}

#[test]
fn test_tactic_creation() {
    let tactic = BvBoundsTactic::new();
    assert_eq!(tactic.stats().bounds_tightened, 0);
}

#[test]
fn test_propagate() {
    let mut tactic = BvBoundsTactic::new();

    let mut intervals = vec![Interval::new(0, 10, 8), Interval::new(5, 15, 8)];

    tactic.propagate(&mut intervals);

    assert!(tactic.stats().propagation_rounds > 0);
}

#[test]
fn test_detect_conflicts() {
    let mut tactic = BvBoundsTactic::new();

    // Create invalid interval
    let mut interval = Interval::new(0, 10, 8);
    interval.lower = 20;

    let has_conflict = tactic.detect_conflicts(&[interval]);

    assert!(has_conflict);
    assert_eq!(tactic.stats().conflicts_detected, 1);
}
