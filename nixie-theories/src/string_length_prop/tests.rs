//! `tests`: tests for `string_length_prop`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_length_domain_unbounded() {
    let domain = LengthDomain::unbounded();
    assert_eq!(domain.min, 0);
    assert_eq!(domain.max, None);
    assert!(!domain.is_empty());
    assert!(!domain.is_point());
}

#[test]
fn test_length_domain_point() {
    let domain = LengthDomain::point(5);
    assert_eq!(domain.min, 5);
    assert_eq!(domain.max, Some(5));
    assert!(!domain.is_empty());
    assert!(domain.is_point());
}

#[test]
fn test_length_domain_empty() {
    let domain = LengthDomain::bounded(10, 5); // min > max
    assert!(domain.is_empty());
}

#[test]
fn test_length_domain_intersect() {
    let d1 = LengthDomain::bounded(0, 10);
    let d2 = LengthDomain::bounded(5, 15);

    let intersection = d1.intersect(&d2);
    assert_eq!(intersection.min, 5);
    assert_eq!(intersection.max, Some(10));
}

#[test]
fn test_length_domain_intersect_unbounded() {
    let d1 = LengthDomain::unbounded();
    let d2 = LengthDomain::bounded(5, 10);

    let intersection = d1.intersect(&d2);
    assert_eq!(intersection.min, 5);
    assert_eq!(intersection.max, Some(10));
}

#[test]
fn test_length_domain_add() {
    let domain = LengthDomain::bounded(5, 10);
    let shifted = domain.add(3);

    assert_eq!(shifted.min, 8);
    assert_eq!(shifted.max, Some(13));
}

#[test]
fn test_length_domain_sub() {
    let domain = LengthDomain::bounded(10, 20);
    let shifted = domain.sub(5);

    assert_eq!(shifted.min, 5);
    assert_eq!(shifted.max, Some(15));
}

#[test]
fn test_length_domain_sub_negative() {
    let domain = LengthDomain::bounded(3, 5);
    let shifted = domain.sub(10); // Would go negative

    // Should clamp to 0 (lengths are non-negative)
    assert_eq!(shifted.min, 0);
    assert_eq!(shifted.max, Some(0));
}

#[test]
fn test_length_propagator_creation() {
    let prop = LengthPropagator::new();
    assert_eq!(prop.stats().domain_refinements, 0);
    assert!(!prop.has_conflict());
}

#[test]
fn test_length_propagator_set_domain() {
    let mut prop = LengthPropagator::new();

    let term = TermId::new(1);
    let domain = LengthDomain::bounded(5, 10);

    prop.set_domain(term, domain.clone());

    assert_eq!(prop.get_domain(term), domain);
}

#[test]
fn test_length_propagator_refine() {
    let mut prop = LengthPropagator::new();

    let term = TermId::new(1);
    prop.set_domain(term, LengthDomain::bounded(0, 20));

    // Refine to [5, 10]
    prop.refine_domain(term, LengthDomain::bounded(5, 10));

    let refined = prop.get_domain(term);
    assert_eq!(refined.min, 5);
    assert_eq!(refined.max, Some(10));
    assert_eq!(prop.stats().domain_refinements, 1);
}

#[test]
fn test_constraint_equal() {
    let mut prop = LengthPropagator::new();

    let term = TermId::new(1);
    prop.add_constraint(LengthConstraint::Equal(term, 5));

    let changed = prop.propagate();
    assert!(changed);

    let domain = prop.get_domain(term);
    assert!(domain.is_point());
    assert_eq!(domain.min, 5);
}

#[test]
fn test_constraint_less_eq() {
    let mut prop = LengthPropagator::new();

    let term = TermId::new(1);
    prop.add_constraint(LengthConstraint::LessEq(term, 10));

    prop.propagate();

    let domain = prop.get_domain(term);
    assert_eq!(domain.min, 0);
    assert_eq!(domain.max, Some(10));
}

#[test]
fn test_constraint_concat() {
    let mut prop = LengthPropagator::new();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    // Set initial domains
    prop.set_domain(x, LengthDomain::bounded(2, 3));
    prop.set_domain(y, LengthDomain::bounded(3, 4));

    // Add: len(x) + len(y) = len(z)
    prop.add_constraint(LengthConstraint::Concat(x, y, z));

    prop.propagate();

    // len(z) should be >= 2 + 3 = 5
    let domain_z = prop.get_domain(z);
    assert!(domain_z.min >= 5);
}

#[test]
fn test_conflict_detection() {
    let mut prop = LengthPropagator::new();

    let term = TermId::new(1);
    prop.set_domain(term, LengthDomain::bounded(10, 5)); // Empty domain

    assert!(prop.has_conflict());
    assert_eq!(prop.stats().length_conflicts, 1);
}

#[test]
fn test_propagator_clear() {
    let mut prop = LengthPropagator::new();

    prop.set_domain(TermId::new(1), LengthDomain::point(5));
    prop.add_constraint(LengthConstraint::Equal(TermId::new(2), 10));

    assert!(!prop.domains.is_empty());
    assert!(!prop.constraints.is_empty());

    prop.clear();

    assert!(prop.domains.is_empty());
    assert!(prop.constraints.is_empty());
}

#[test]
fn test_stats_reset() {
    let mut prop = LengthPropagator::new();

    prop.stats.domain_refinements = 100;
    prop.stats.length_conflicts = 10;

    prop.reset_stats();

    assert_eq!(prop.stats().domain_refinements, 0);
    assert_eq!(prop.stats().length_conflicts, 0);
}
