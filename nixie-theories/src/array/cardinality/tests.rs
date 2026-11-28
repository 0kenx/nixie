//! `tests`: tests for `cardinality`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_cardinality_bound_exact() {
    let bound = CardinalityBound::Exact(10);
    assert!(bound.is_finite());
    assert_eq!(bound.max_value(), Some(10));
    assert_eq!(bound.min_value(), 10);
}

#[test]
fn test_cardinality_bound_at_most() {
    let bound = CardinalityBound::AtMost(5);
    assert_eq!(bound.max_value(), Some(5));
    assert_eq!(bound.min_value(), 0);
}

#[test]
fn test_cardinality_bound_range() {
    let bound = CardinalityBound::Range { min: 5, max: 10 };
    assert_eq!(bound.min_value(), 5);
    assert_eq!(bound.max_value(), Some(10));
}

#[test]
fn test_cardinality_bound_infinite() {
    let bound = CardinalityBound::Infinite;
    assert!(!bound.is_finite());
    assert_eq!(bound.max_value(), None);
}

#[test]
fn test_bound_intersection_exact() {
    let b1 = CardinalityBound::Exact(5);
    let b2 = CardinalityBound::Exact(5);
    let result = b1.intersect(&b2);
    assert_eq!(result, Some(CardinalityBound::Exact(5)));

    let b3 = CardinalityBound::Exact(10);
    let result2 = b1.intersect(&b3);
    assert_eq!(result2, None);
}

#[test]
fn test_bound_intersection_at_most() {
    let b1 = CardinalityBound::AtMost(10);
    let b2 = CardinalityBound::AtMost(5);
    let result = b1.intersect(&b2);
    assert_eq!(result, Some(CardinalityBound::AtMost(5)));
}

#[test]
fn test_array_cardinality_constraint() {
    let constraint = ArrayCardinalityConstraint::new(100)
        .with_domain_cardinality(CardinalityBound::Exact(10))
        .with_range_cardinality(CardinalityBound::AtMost(5));

    assert_eq!(constraint.array, 100);
    assert!(constraint.is_finite());
}

#[test]
fn test_constraint_manager() {
    let mut manager = CardinalityConstraintManager::new();

    let constraint =
        ArrayCardinalityConstraint::new(100).with_domain_cardinality(CardinalityBound::Exact(10));

    manager.add_constraint(constraint);

    let retrieved = manager.get_constraint(100);
    assert!(retrieved.is_some());
    assert!(
        retrieved
            .expect("test operation should succeed")
            .is_finite()
    );
}

#[test]
fn test_pigeonhole_violation() {
    let mut manager = CardinalityConstraintManager::new();

    let constraint = PigeonholeConstraint {
        num_pigeons: 11,
        num_holes: 10,
        array: 100,
        indices: vec![],
    };

    let result = manager.add_pigeonhole(constraint);
    assert!(result.is_err());
}

#[test]
fn test_pigeonhole_satisfiable() {
    let mut manager = CardinalityConstraintManager::new();

    let constraint = PigeonholeConstraint {
        num_pigeons: 10,
        num_holes: 10,
        array: 100,
        indices: vec![],
    };

    let result = manager.add_pigeonhole(constraint);
    assert!(result.is_ok());
}

#[test]
fn test_infer_bounds() {
    let mut manager = CardinalityConstraintManager::new();

    let operations = vec![
        ArrayOperation::Store {
            array: 100,
            indices: vec![1],
            value: 42,
        },
        ArrayOperation::Store {
            array: 100,
            indices: vec![2],
            value: 43,
        },
    ];

    manager.infer_bounds(100, &operations);

    let constraint = manager
        .get_constraint(100)
        .expect("test operation should succeed");
    assert!(constraint.modified_locations.is_some());
}

#[test]
fn test_cardinality_reasoner() {
    let mut reasoner = CardinalityReasoner::new();

    let constraint = ArrayCardinalityConstraint::new(100)
        .with_domain_cardinality(CardinalityBound::Exact(10))
        .with_range_cardinality(CardinalityBound::AtMost(10));

    reasoner.add_constraint(constraint);

    let result = reasoner.propagate();
    assert!(result.is_ok());
}

#[test]
fn test_cardinality_conflict() {
    let mut reasoner = CardinalityReasoner::new();

    // Range larger than domain should cause conflict
    let constraint = ArrayCardinalityConstraint::new(100)
        .with_domain_cardinality(CardinalityBound::Exact(10))
        .with_range_cardinality(CardinalityBound::AtLeast(15));

    reasoner.add_constraint(constraint);

    let result = reasoner.propagate();
    assert!(result.is_err());
}

#[test]
fn test_finite_model_constraints() {
    let mut manager = CardinalityConstraintManager::new();

    let constraint = ArrayCardinalityConstraint::new(100)
        .with_domain_cardinality(CardinalityBound::Exact(5))
        .with_range_cardinality(CardinalityBound::AtMost(3));

    manager.add_constraint(constraint);

    let fm_constraints = manager.generate_finite_model_constraints(100);
    assert_eq!(fm_constraints.len(), 2);
}

#[test]
fn test_bound_display() {
    assert_eq!(format!("{}", CardinalityBound::Exact(5)), "= 5");
    assert_eq!(format!("{}", CardinalityBound::AtMost(10)), "≤ 10");
    assert_eq!(format!("{}", CardinalityBound::AtLeast(3)), "≥ 3");
    assert_eq!(
        format!("{}", CardinalityBound::Range { min: 1, max: 10 }),
        "[1, 10]"
    );
    assert_eq!(format!("{}", CardinalityBound::Infinite), "∞");
}

#[test]
fn test_symmetry_patterns() {
    let patterns = [
        SymmetryPattern::Lexicographic,
        SymmetryPattern::ValueOrdering,
        SymmetryPattern::IndexOrdering,
    ];
    assert_eq!(patterns.len(), 3);
}

#[test]
fn test_bound_intersection_range() {
    let b1 = CardinalityBound::Range { min: 5, max: 15 };
    let b2 = CardinalityBound::Range { min: 10, max: 20 };
    let result = b1.intersect(&b2);
    assert_eq!(result, Some(CardinalityBound::Range { min: 10, max: 15 }));
}

#[test]
fn test_bound_intersection_incompatible_range() {
    let b1 = CardinalityBound::Range { min: 5, max: 10 };
    let b2 = CardinalityBound::Range { min: 15, max: 20 };
    let result = b1.intersect(&b2);
    assert_eq!(result, None);
}
