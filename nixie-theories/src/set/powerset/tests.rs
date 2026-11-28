//! `tests`: tests for `powerset`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_powerset_builder() {
    let builder = PowersetBuilder::new().with_base(vec![1, 2]);
    let powerset = builder.build();

    assert_eq!(powerset.len(), 4); // {}, {1}, {2}, {1,2}
}

#[test]
fn test_powerset_iterator() {
    let iter = PowersetIter::new(vec![1, 2]);
    let powerset: Vec<_> = iter.collect();

    assert_eq!(powerset.len(), 4);
}

#[test]
fn test_powerset_iterator_size_hint() {
    let iter = PowersetIter::new(vec![1, 2, 3]);
    assert_eq!(iter.size_hint(), (8, Some(8)));
}

#[test]
fn test_powerset_constraint_check_cardinality() {
    let constraint = PowersetConstraint::new(SetVarId(0), SetVarId(1), 0);

    assert_eq!(constraint.check_cardinality(0), Some(1));
    assert_eq!(constraint.check_cardinality(3), Some(8));
    assert_eq!(constraint.check_cardinality(10), Some(1024));
    assert_eq!(constraint.check_cardinality(50), None); // Too large
}
