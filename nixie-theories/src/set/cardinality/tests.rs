//! `tests`: tests for `cardinality`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_card_constraint_kind_check() {
    assert!(CardConstraintKind::Equal.check(5, 5));
    assert!(!CardConstraintKind::Equal.check(4, 5));

    assert!(CardConstraintKind::Le.check(4, 5));
    assert!(CardConstraintKind::Le.check(5, 5));
    assert!(!CardConstraintKind::Le.check(6, 5));

    assert!(CardConstraintKind::Ge.check(6, 5));
    assert!(CardConstraintKind::Ge.check(5, 5));
    assert!(!CardConstraintKind::Ge.check(4, 5));
}

#[test]
fn test_card_constraint_bounds() {
    let (lower, upper) = CardConstraintKind::Equal.bounds(5);
    assert_eq!(lower, Some(5));
    assert_eq!(upper, Some(5));

    let (lower, upper) = CardConstraintKind::Le.bounds(10);
    assert_eq!(lower, None);
    assert_eq!(upper, Some(10));

    let (lower, upper) = CardConstraintKind::Ge.bounds(3);
    assert_eq!(lower, Some(3));
    assert_eq!(upper, None);
}

#[test]
fn test_card_domain_tighten() {
    let mut domain = CardDomain::new(0, Some(10));

    assert!(domain.tighten_lower(5));
    assert_eq!(domain.lower, 5);

    assert!(domain.tighten_upper(8));
    assert_eq!(domain.upper, Some(8));

    // Try to tighten beyond limits
    assert!(!domain.tighten_lower(9)); // Would create conflict
    assert!(!domain.tighten_upper(4)); // Would create conflict
}

#[test]
fn test_card_domain_singleton() {
    let domain = CardDomain::singleton(5);
    assert_eq!(domain.lower, 5);
    assert_eq!(domain.upper, Some(5));
    assert_eq!(domain.exact, Some(5));
}

#[test]
fn test_card_domain_intersect() {
    let d1 = CardDomain::new(2, Some(8));
    let d2 = CardDomain::new(5, Some(10));

    let result = d1.intersect(&d2).expect("test operation should succeed");
    assert_eq!(result.lower, 5);
    assert_eq!(result.upper, Some(8));
}

#[test]
fn test_card_domain_intersect_empty() {
    let d1 = CardDomain::new(8, Some(10));
    let d2 = CardDomain::new(2, Some(5));

    let result = d1.intersect(&d2);
    assert!(result.is_none()); // Empty intersection
}

#[test]
fn test_card_domain_union() {
    let d1 = CardDomain::new(2, Some(8));
    let d2 = CardDomain::new(5, Some(10));

    let result = d1.union(&d2);
    assert_eq!(result.lower, 2);
    assert_eq!(result.upper, Some(10));
}

#[test]
fn test_card_propagator_add_constraint() {
    let mut prop = CardPropagator::new();
    let var = SetVarId(0);

    let constraint = CardConstraint::new(var, CardConstraintKind::Le, 10, 0);
    assert!(prop.add_constraint(constraint).is_ok());

    let domain = prop.get_domain(var);
    assert_eq!(domain.upper, Some(10));
}

#[test]
fn test_card_propagator_conflict() {
    let mut prop = CardPropagator::new();
    let var = SetVarId(0);

    prop.add_constraint(CardConstraint::new(var, CardConstraintKind::Ge, 10, 0))
        .expect("test operation should succeed");

    // This should conflict
    let result = prop.add_constraint(CardConstraint::new(var, CardConstraintKind::Le, 5, 0));
    assert!(result.is_err());
}

#[test]
fn test_card_propagator_union() {
    let mut prop = CardPropagator::new();
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);

    // |lhs| ∈ [2, 5]
    prop.get_domain(lhs).tighten_lower(2);
    prop.get_domain(lhs).tighten_upper(5);

    // |rhs| ∈ [3, 4]
    prop.get_domain(rhs).tighten_lower(3);
    prop.get_domain(rhs).tighten_upper(4);

    prop.propagate_union(lhs, rhs, result)
        .expect("test operation should succeed");

    let result_domain = prop.get_domain(result);
    assert_eq!(result_domain.lower, 3); // max(2, 3)
    assert_eq!(result_domain.upper, Some(9)); // 5 + 4
}

#[test]
fn test_card_propagator_intersection() {
    let mut prop = CardPropagator::new();
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);

    // |lhs| ∈ [2, 5]
    prop.get_domain(lhs).tighten_lower(2);
    prop.get_domain(lhs).tighten_upper(5);

    // |rhs| ∈ [3, 4]
    prop.get_domain(rhs).tighten_lower(3);
    prop.get_domain(rhs).tighten_upper(4);

    prop.propagate_intersection(lhs, rhs, result)
        .expect("test operation should succeed");

    let result_domain = prop.get_domain(result);
    assert_eq!(result_domain.upper, Some(4)); // min(5, 4)
}
