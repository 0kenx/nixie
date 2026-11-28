//! `tests`: tests for `membership`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_member_domain() {
    let d1 = MemberDomain::True;
    let d2 = MemberDomain::False;
    let d3 = MemberDomain::Unknown;

    assert!(d1.is_determined());
    assert!(d2.is_determined());
    assert!(!d3.is_determined());

    assert_eq!(d1.value(), Some(true));
    assert_eq!(d2.value(), Some(false));
    assert_eq!(d3.value(), None);
}

#[test]
fn test_member_domain_intersect() {
    assert_eq!(
        MemberDomain::True.intersect(&MemberDomain::True),
        Some(MemberDomain::True)
    );
    assert_eq!(
        MemberDomain::True.intersect(&MemberDomain::Unknown),
        Some(MemberDomain::True)
    );
    assert_eq!(MemberDomain::True.intersect(&MemberDomain::False), None);

    assert_eq!(
        MemberDomain::Unknown.intersect(&MemberDomain::Unknown),
        Some(MemberDomain::Unknown)
    );
}

#[test]
fn test_member_propagator_add_constraint() {
    let mut prop = MemberPropagator::new();

    let constraint = MemberConstraint::new(42, SetVarId(0), true, 0);
    assert!(prop.add_constraint(constraint).is_ok());

    let var = MemberVar::new(42, SetVarId(0));
    assert_eq!(prop.get_domain(var), MemberDomain::True);
}

#[test]
fn test_member_propagator_conflict() {
    let mut prop = MemberPropagator::new();

    prop.add_constraint(MemberConstraint::new(42, SetVarId(0), true, 0))
        .expect("test operation should succeed");

    let result = prop.add_constraint(MemberConstraint::new(42, SetVarId(0), false, 0));
    assert!(result.is_err());
}

#[test]
fn test_member_propagator_union() {
    let mut prop = MemberPropagator::new();
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);

    // 42 ∈ lhs
    prop.add_constraint(MemberConstraint::new(42, lhs, true, 0))
        .expect("test operation should succeed");

    let vars = vec![
        SetVar::new(lhs, "lhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(rhs, "rhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(
            result,
            "result".to_string(),
            super::super::SetSort::IntSet,
            0,
        ),
    ];

    prop.propagate_union(lhs, rhs, result, &vars)
        .expect("test operation should succeed");

    // 42 should be in result
    let result_var = MemberVar::new(42, result);
    assert_eq!(prop.get_domain(result_var), MemberDomain::True);
}

#[test]
fn test_member_propagator_intersection() {
    let mut prop = MemberPropagator::new();
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);

    // 42 ∈ lhs
    prop.add_constraint(MemberConstraint::new(42, lhs, true, 0))
        .expect("test operation should succeed");
    // 42 ∈ rhs
    prop.add_constraint(MemberConstraint::new(42, rhs, true, 0))
        .expect("test operation should succeed");

    let vars = vec![
        SetVar::new(lhs, "lhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(rhs, "rhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(
            result,
            "result".to_string(),
            super::super::SetSort::IntSet,
            0,
        ),
    ];

    prop.propagate_intersection(lhs, rhs, result, &vars)
        .expect("test operation should succeed");

    // 42 should be in result
    let result_var = MemberVar::new(42, result);
    assert_eq!(prop.get_domain(result_var), MemberDomain::True);
}

#[test]
fn test_member_propagator_difference() {
    let mut prop = MemberPropagator::new();
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);

    // 42 ∈ lhs
    prop.add_constraint(MemberConstraint::new(42, lhs, true, 0))
        .expect("test operation should succeed");
    // 42 ∉ rhs
    prop.add_constraint(MemberConstraint::new(42, rhs, false, 0))
        .expect("test operation should succeed");

    let vars = vec![
        SetVar::new(lhs, "lhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(rhs, "rhs".to_string(), super::super::SetSort::IntSet, 0),
        SetVar::new(
            result,
            "result".to_string(),
            super::super::SetSort::IntSet,
            0,
        ),
    ];

    prop.propagate_difference(lhs, rhs, result, &vars)
        .expect("test operation should succeed");

    // 42 should be in result
    let result_var = MemberVar::new(42, result);
    assert_eq!(prop.get_domain(result_var), MemberDomain::True);
}
