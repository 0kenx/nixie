//! `tests`: tests for `operations`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_union_propagation() {
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);
    let union = SetUnion::new(lhs, rhs, result);

    let mut lhs_members = FxHashSet::default();
    lhs_members.insert(1);
    lhs_members.insert(2);

    let mut rhs_members = FxHashSet::default();
    rhs_members.insert(3);

    let lhs_non = FxHashSet::default();
    let rhs_non = FxHashSet::default();

    let (result_must, _) = union.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

    assert!(result_must.contains(&1));
    assert!(result_must.contains(&2));
    assert!(result_must.contains(&3));
    assert_eq!(result_must.len(), 3);
}

#[test]
fn test_intersection_propagation() {
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);
    let intersection = SetIntersection::new(lhs, rhs, result);

    let mut lhs_members = FxHashSet::default();
    lhs_members.insert(1);
    lhs_members.insert(2);
    lhs_members.insert(3);

    let mut rhs_members = FxHashSet::default();
    rhs_members.insert(2);
    rhs_members.insert(3);
    rhs_members.insert(4);

    let lhs_non = FxHashSet::default();
    let rhs_non = FxHashSet::default();

    let (result_must, _) = intersection.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

    assert!(!result_must.contains(&1));
    assert!(result_must.contains(&2));
    assert!(result_must.contains(&3));
    assert!(!result_must.contains(&4));
    assert_eq!(result_must.len(), 2);
}

#[test]
fn test_difference_propagation() {
    let lhs = SetVarId(0);
    let rhs = SetVarId(1);
    let result = SetVarId(2);
    let difference = SetDifference::new(lhs, rhs, result);

    let mut lhs_members = FxHashSet::default();
    lhs_members.insert(1);
    lhs_members.insert(2);
    lhs_members.insert(3);

    let mut rhs_members = FxHashSet::default();
    rhs_members.insert(2);
    rhs_members.insert(4);

    let mut rhs_non = FxHashSet::default();
    rhs_non.insert(1);
    rhs_non.insert(3);

    let lhs_non = FxHashSet::default();

    let (result_must, result_must_not) =
        difference.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

    // 1 ∈ lhs and 1 ∉ rhs, so 1 ∈ result
    assert!(result_must.contains(&1));
    // 3 ∈ lhs and 3 ∉ rhs, so 3 ∈ result
    assert!(result_must.contains(&3));
    // 2 ∈ rhs, so 2 ∉ result
    assert!(result_must_not.contains(&2));
}

#[test]
fn test_complement_propagation() {
    let set = SetVarId(0);
    let result = SetVarId(1);

    let mut universe = FxHashSet::default();
    for i in 1..=5 {
        universe.insert(i);
    }

    let complement = SetComplement::new(set, result, Some(universe));

    let mut set_members = FxHashSet::default();
    set_members.insert(1);
    set_members.insert(2);

    let mut set_non = FxHashSet::default();
    set_non.insert(4);
    set_non.insert(5);

    let (result_must, result_must_not) = complement.propagate(&set_members, &set_non);

    // 4, 5 ∉ set, so they ∈ result
    assert!(result_must.contains(&4));
    assert!(result_must.contains(&5));
    // 1, 2 ∈ set, so they ∉ result
    assert!(result_must_not.contains(&1));
    assert!(result_must_not.contains(&2));
}

#[test]
fn test_union_cardinality_bounds() {
    let union = SetUnion::new(SetVarId(0), SetVarId(1), SetVarId(2));

    let lhs_card = (2, Some(5));
    let rhs_card = (3, Some(4));

    let (lower, upper) = union.cardinality_bounds(lhs_card, rhs_card);

    assert_eq!(lower, 3); // max(2, 3)
    assert_eq!(upper, Some(9)); // 5 + 4
}

#[test]
fn test_intersection_cardinality_bounds() {
    let intersection = SetIntersection::new(SetVarId(0), SetVarId(1), SetVarId(2));

    let lhs_card = (2, Some(5));
    let rhs_card = (3, Some(4));

    let (lower, upper) = intersection.cardinality_bounds(lhs_card, rhs_card);

    assert_eq!(lower, 0);
    assert_eq!(upper, Some(4)); // min(5, 4)
}

#[test]
fn test_set_op_builder() {
    let builder = SetOpBuilder::new()
        .union(SetVarId(0), SetVarId(1), SetVarId(2))
        .intersection(SetVarId(2), SetVarId(3), SetVarId(4));

    let ops = builder.build();
    assert_eq!(ops.len(), 2);
}

// ========  ========
// `NarySetOp::flatten` / `collect_leaves` cycle-safety regression tests
// (audit: a cyclic `result_to_idx` chain made the leaf-collecting
// recursion loop forever; `flatten` itself had no prior test coverage).
// ========  ========
