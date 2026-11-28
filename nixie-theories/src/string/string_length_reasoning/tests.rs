//! `tests`: tests for `string_length_reasoning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_length_bound_exact() {
    let bound = LengthBound::exact(5);
    assert!(bound.is_exact());
    assert_eq!(bound.exact_value(), Some(5));
    assert!(bound.is_satisfiable());
}

#[test]
fn test_length_bound_range() {
    let bound = LengthBound::range(2, Some(10));
    assert!(!bound.is_exact());
    assert_eq!(bound.exact_value(), None);
    assert!(bound.is_satisfiable());
}

#[test]
fn test_length_bound_intersection() {
    let b1 = LengthBound::range(0, Some(10));
    let b2 = LengthBound::range(5, Some(15));
    let intersection = b1.intersect(&b2).expect("should intersect");
    assert_eq!(intersection.lower, 5);
    assert_eq!(intersection.upper, Some(10));
}

#[test]
fn test_length_bound_empty_intersection() {
    let b1 = LengthBound::range(0, Some(5));
    let b2 = LengthBound::range(10, Some(15));
    assert!(b1.intersect(&b2).is_none());
}

#[test]
fn test_length_bound_negative_unsatisfiable() {
    let bound = LengthBound::exact(-1);
    assert!(!bound.is_satisfiable());
}

#[test]
fn test_add_exact_length() {
    let mut solver = LengthSolver::new();
    let var = TermId(0);
    solver.add_length_var(var, TermId(1));

    assert!(solver.add_exact_length(var, 5).is_ok());
    let bound = solver.get_length_bound(var).expect("should exist");
    assert_eq!(bound.exact_value(), Some(5));
}

#[test]
fn test_add_negative_length_fails() {
    let mut solver = LengthSolver::new();
    let var = TermId(0);
    solver.add_length_var(var, TermId(1));

    assert!(solver.add_exact_length(var, -1).is_err());
}

#[test]
fn test_conflicting_bounds() {
    let mut solver = LengthSolver::new();
    let var = TermId(0);
    solver.add_length_var(var, TermId(1));

    assert!(solver.add_exact_length(var, 5).is_ok());
    assert!(solver.add_exact_length(var, 10).is_err());
}

#[test]
fn test_concat_forward_propagation() {
    let mut solver = LengthSolver::new();
    let s1 = TermId(0);
    let s2 = TermId(1);
    let result = TermId(2);

    solver.add_length_var(s1, TermId(10));
    solver.add_length_var(s2, TermId(11));
    solver.add_length_var(result, TermId(12));

    solver
        .add_exact_length(s1, 3)
        .expect("test operation should succeed");
    solver
        .add_exact_length(s2, 4)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Concat {
        result,
        operands: vec![s1, s2],
    });

    let deductions = solver.propagate().expect("test operation should succeed");
    assert!(!deductions.is_empty());

    let result_bound = solver.get_length_bound(result).expect("should exist");
    assert_eq!(result_bound.exact_value(), Some(7));
}

#[test]
fn test_concat_backward_propagation() {
    let mut solver = LengthSolver::new();
    let s1 = TermId(0);
    let s2 = TermId(1);
    let result = TermId(2);

    solver.add_length_var(s1, TermId(10));
    solver.add_length_var(s2, TermId(11));
    solver.add_length_var(result, TermId(12));

    solver
        .add_exact_length(s1, 3)
        .expect("test operation should succeed");
    solver
        .add_exact_length(result, 7)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Concat {
        result,
        operands: vec![s1, s2],
    });

    let _deductions = solver.propagate().expect("test operation should succeed");

    let s2_bound = solver.get_length_bound(s2).expect("should exist");
    assert_eq!(s2_bound.exact_value(), Some(4));
}

#[test]
fn test_substr_propagation() {
    let mut solver = LengthSolver::new();
    let source = TermId(0);
    let result = TermId(1);
    let offset = TermId(2);
    let length = TermId(3);

    solver.add_length_var(source, TermId(10));
    solver.add_length_var(result, TermId(11));

    solver
        .add_exact_length(source, 10)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Substr {
        result,
        source,
        offset,
        length,
    });

    let _ = solver.propagate();

    let result_bound = solver.get_length_bound(result).expect("should exist");
    assert!(result_bound.upper.is_some());
    assert!(result_bound.upper.expect("test operation should succeed") <= 10);
}

#[test]
fn test_at_propagation() {
    let mut solver = LengthSolver::new();
    let source = TermId(0);
    let result = TermId(1);
    let position = TermId(2);

    solver.add_length_var(source, TermId(10));
    solver.add_length_var(result, TermId(11));

    solver.add_operation(StringOp::At {
        result,
        source,
        position,
    });

    let _ = solver.propagate();

    let result_bound = solver.get_length_bound(result).expect("should exist");
    assert_eq!(result_bound.exact_value(), Some(1));
}

#[test]
fn test_contains_length_constraint() {
    let mut solver = LengthSolver::new();
    let source = TermId(0);
    let pattern = TermId(1);

    solver.add_length_var(source, TermId(10));
    solver.add_length_var(pattern, TermId(11));

    solver
        .add_exact_length(pattern, 5)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Contains { source, pattern });

    let _ = solver.propagate();

    let source_bound = solver.get_length_bound(source).expect("should exist");
    assert!(source_bound.lower >= 5);
}

#[test]
fn test_contains_conflict() {
    let mut solver = LengthSolver::new();
    let source = TermId(0);
    let pattern = TermId(1);

    solver.add_length_var(source, TermId(10));
    solver.add_length_var(pattern, TermId(11));

    solver
        .add_exact_length(source, 3)
        .expect("test operation should succeed");
    solver
        .add_exact_length(pattern, 5)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Contains { source, pattern });

    assert!(solver.propagate().is_err());
    assert!(solver.get_conflict().is_some());
}

#[test]
fn test_prefix_propagation() {
    let mut solver = LengthSolver::new();
    let pattern = TermId(0);
    let source = TermId(1);

    solver.add_length_var(pattern, TermId(10));
    solver.add_length_var(source, TermId(11));

    solver
        .add_exact_length(pattern, 4)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Prefix { pattern, source });

    let _ = solver.propagate();

    let source_bound = solver.get_length_bound(source).expect("should exist");
    assert!(source_bound.lower >= 4);
}

#[test]
fn test_arithmetic_abstraction() {
    let mut solver = LengthSolver::new();
    let s1 = TermId(0);
    let s2 = TermId(1);
    let result = TermId(2);

    solver.add_length_var(s1, TermId(10));
    solver.add_length_var(s2, TermId(11));
    solver.add_length_var(result, TermId(12));

    solver
        .add_exact_length(s1, 5)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Concat {
        result,
        operands: vec![s1, s2],
    });

    let arith_constraints = solver.abstract_to_arithmetic();
    assert!(!arith_constraints.is_empty());

    // Should have exact constraint for s1
    let has_exact = arith_constraints.iter().any(|c| {
            matches!(c, ArithmeticConstraint::Exact { var, value } if *var == TermId(10) && *value == 5)
        });
    assert!(has_exact);

    // Should have linear constraint for concat
    let has_linear = arith_constraints
        .iter()
        .any(|c| matches!(c, ArithmeticConstraint::Linear { .. }));
    assert!(has_linear);
}

#[test]
fn test_multiple_concat() {
    let mut solver = LengthSolver::new();
    let s1 = TermId(0);
    let s2 = TermId(1);
    let s3 = TermId(2);
    let result = TermId(3);

    solver.add_length_var(s1, TermId(10));
    solver.add_length_var(s2, TermId(11));
    solver.add_length_var(s3, TermId(12));
    solver.add_length_var(result, TermId(13));

    solver
        .add_exact_length(s1, 2)
        .expect("test operation should succeed");
    solver
        .add_exact_length(s2, 3)
        .expect("test operation should succeed");
    solver
        .add_exact_length(s3, 4)
        .expect("test operation should succeed");

    solver.add_operation(StringOp::Concat {
        result,
        operands: vec![s1, s2, s3],
    });

    let _ = solver.propagate().expect("test operation should succeed");

    let result_bound = solver.get_length_bound(result).expect("should exist");
    assert_eq!(result_bound.exact_value(), Some(9));
}

#[test]
fn test_stats() {
    let mut solver = LengthSolver::new();
    let s1 = TermId(0);
    let s2 = TermId(1);

    solver.add_length_var(s1, TermId(10));
    solver.add_length_var(s2, TermId(11));
    solver
        .add_exact_length(s1, 5)
        .expect("test operation should succeed");

    let stats = solver.stats();
    assert_eq!(stats.num_length_vars, 2);
    assert_eq!(stats.num_exact_bounds, 1);
}

#[test]
fn test_bound_tighten() {
    let mut b1 = LengthBound::range(0, Some(10));
    let b2 = LengthBound::range(5, Some(8));
    assert!(b1.tighten(&b2));
    assert_eq!(b1.lower, 5);
    assert_eq!(b1.upper, Some(8));
}

#[test]
fn test_unbounded_intersection() {
    let b1 = LengthBound::unbounded();
    let b2 = LengthBound::range(5, Some(10));
    let intersection = b1.intersect(&b2).expect("should intersect");
    assert_eq!(intersection.lower, 5);
    assert_eq!(intersection.upper, Some(10));
}
