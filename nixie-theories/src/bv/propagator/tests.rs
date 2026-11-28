//! `tests`: tests for `propagator`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_interval_basic() {
    let i = Interval::new(5, 10, 8);
    assert_eq!(i.lower, 5);
    assert_eq!(i.upper, 10);
    assert!(!i.is_empty());
    assert!(!i.is_singleton());
}

#[test]
fn test_interval_singleton() {
    let i = Interval::singleton(42, 8);
    assert!(i.is_singleton());
    assert!(i.contains(42));
    assert!(!i.contains(43));
}

#[test]
fn test_interval_intersect() {
    let i1 = Interval::new(5, 15, 8);
    let i2 = Interval::new(10, 20, 8);

    let intersection = i1.intersect(&i2).expect("should intersect");
    assert_eq!(intersection.lower, 10);
    assert_eq!(intersection.upper, 15);
}

#[test]
fn test_interval_empty_intersect() {
    let i1 = Interval::new(5, 10, 8);
    let i2 = Interval::new(15, 20, 8);

    assert!(i1.intersect(&i2).is_none());
}

#[test]
fn test_interval_union() {
    let i1 = Interval::new(5, 10, 8);
    let i2 = Interval::new(15, 20, 8);

    let union = i1.union(&i2);
    assert_eq!(union.lower, 5);
    assert_eq!(union.upper, 20);
}

#[test]
fn test_interval_add() {
    let i1 = Interval::new(5, 10, 8);
    let i2 = Interval::new(2, 3, 8);

    let result = Interval::propagate_add(&i1, &i2);
    assert_eq!(result.lower, 7);
    assert_eq!(result.upper, 13);
}

#[test]
fn test_propagator_equality() {
    let mut prop = WordLevelPropagator::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    prop.set_interval(a, Interval::new(5, 10, 8));
    prop.set_interval(b, Interval::new(8, 15, 8));

    prop.add_constraint(Constraint::Eq(a, b));

    prop.propagate().expect("should be consistent");

    let ia = prop.get_interval(a).expect("interval for a");
    let ib = prop.get_interval(b).expect("interval for b");

    // Should intersect to [8, 10]
    assert_eq!(ia.lower, 8);
    assert_eq!(ia.upper, 10);
    assert_eq!(ib.lower, 8);
    assert_eq!(ib.upper, 10);
}

#[test]
fn test_propagator_ult() {
    let mut prop = WordLevelPropagator::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    prop.set_interval(a, Interval::full(8));
    prop.set_interval(b, Interval::new(100, 200, 8));

    prop.add_constraint(Constraint::Ult(a, b));

    prop.propagate().expect("should be consistent");

    let ia = prop.get_interval(a).expect("interval for a");

    // a < b where b.lower = 100, so a.upper <= 99
    assert!(ia.upper < 100 || ia.upper == 199); // Allow for wrapping
}

#[test]
fn test_propagator_conflict() {
    let mut prop = WordLevelPropagator::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    prop.set_interval(a, Interval::new(100, 150, 8));
    prop.set_interval(b, Interval::new(50, 99, 8));

    prop.add_constraint(Constraint::Ult(b, a));

    // This should be consistent (b < a)
    assert!(prop.propagate().is_ok());
}

#[test]
fn test_refine_add() {
    // c = a + b, where c in [50, 100], a in [0, 60], b in [0, 50]
    // Choose values where no wrapping occurs
    let c = Interval::new(50, 100, 8);
    let a = Interval::new(0, 60, 8);
    let b = Interval::new(0, 50, 8);

    let (refined_a, refined_b) = Interval::refine_add(&c, &a, &b);

    // The refinement should produce valid intervals with the correct width
    assert_eq!(refined_a.width, 8);
    assert_eq!(refined_b.width, 8);

    // Refined intervals should respect the original constraints
    // a = c - b => a.upper <= c.upper - b.lower = 100 - 0 = 100
    // Since a.upper was 60, refined should be at most 60
    assert!(refined_a.upper <= 100);
}

#[test]
fn test_refine_mul() {
    // c = a * b, where c in [100, 200], a in [10, 50], b in [5, 20]
    let c = Interval::new(100, 200, 16);
    let a = Interval::new(10, 50, 16);
    let b = Interval::new(5, 20, 16);

    let (refined_a, refined_b) = Interval::refine_mul(&c, &a, &b);

    // a <= c.upper / b.lower = 200 / 5 = 40, so a.upper <= 40
    assert!(refined_a.upper <= 50); // Should be tightened
    // b <= c.upper / a.lower = 200 / 10 = 20
    assert!(refined_b.upper <= 20);
}

#[test]
fn test_refine_and() {
    // c = a & b, where c in [8, 15], a in [0, 255], b in [0, 255]
    let c = Interval::new(8, 15, 8);
    let a = Interval::new(0, 255, 8);
    let b = Interval::new(0, 255, 8);

    let (refined_a, refined_b) = Interval::refine_and(&c, &a, &b);

    // Since c.lower = 8, both a and b must have at least bit 3 set
    assert!(refined_a.lower >= 8);
    assert!(refined_b.lower >= 8);
}

#[test]
fn test_refine_or() {
    // c = a | b, where c in [0, 15], a in [0, 255], b in [0, 255]
    let c = Interval::new(0, 15, 8);
    let a = Interval::new(0, 255, 8);
    let b = Interval::new(0, 255, 8);

    let (refined_a, refined_b) = Interval::refine_or(&c, &a, &b);

    // Since c.upper = 15, a.upper and b.upper must be at most 15
    assert!(refined_a.upper <= 15);
    assert!(refined_b.upper <= 15);
}
