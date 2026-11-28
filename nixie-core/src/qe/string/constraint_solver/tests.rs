//! `tests`: tests for `constraint_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_string_constraint_solver() {
    let solver = StringConstraintSolver::new();
    assert_eq!(solver.stats.length_propagations, 0);
}

#[test]
fn test_length_constraint() {
    let mut solver = StringConstraintSolver::new();

    solver
        .add_length_constraint(
            "x".to_string(),
            Some(BigInt::from(5)),
            Some(BigInt::from(10)),
        )
        .expect("test operation should succeed");

    let bound = solver.get_length_bound("x");
    assert_eq!(bound.min_length, BigInt::from(5));
    assert_eq!(bound.max_length, Some(BigInt::from(10)));
}

#[test]
fn test_length_conflict() {
    let mut solver = StringConstraintSolver::new();

    solver
        .add_length_constraint("x".to_string(), Some(BigInt::from(10)), None)
        .expect("test operation should succeed");

    let result = solver.add_length_constraint("x".to_string(), None, Some(BigInt::from(5)));

    assert!(result.is_err());
    assert_eq!(solver.stats.conflicts_detected, 1);
}

#[test]
fn test_concat_constraint() {
    let mut solver = StringConstraintSolver::new();

    // x = "hello" (len 5), y = "world" (len 5)
    solver
        .add_length_constraint(
            "x".to_string(),
            Some(BigInt::from(5)),
            Some(BigInt::from(5)),
        )
        .expect("test operation should succeed");
    solver
        .add_length_constraint(
            "y".to_string(),
            Some(BigInt::from(5)),
            Some(BigInt::from(5)),
        )
        .expect("test operation should succeed");

    // z = x · y
    solver
        .add_concat_constraint("z".to_string(), "x".to_string(), "y".to_string())
        .expect("test operation should succeed");

    let z_bound = solver.get_length_bound("z");
    assert_eq!(z_bound.min_length, BigInt::from(10));
    assert_eq!(z_bound.max_length, Some(BigInt::from(10)));
}

#[test]
fn test_regex_char() {
    let mut solver = StringConstraintSolver::new();

    solver.add_regex_constraint("x".to_string(), RegexPattern::Char('a'));

    let bound = solver.get_length_bound("x");
    assert_eq!(bound.min_length, BigInt::one());
    assert_eq!(bound.max_length, Some(BigInt::one()));
}

#[test]
fn test_regex_star() {
    let mut solver = StringConstraintSolver::new();

    let pattern = RegexPattern::Star(Box::new(RegexPattern::Char('a')));
    solver.add_regex_constraint("x".to_string(), pattern);

    let bound = solver.get_length_bound("x");
    assert_eq!(bound.min_length, BigInt::zero());
    assert_eq!(bound.max_length, None); // Unbounded
}

#[test]
fn test_contains_constraint() {
    let mut solver = StringConstraintSolver::new();

    solver
        .add_length_constraint(
            "needle".to_string(),
            Some(BigInt::from(3)),
            Some(BigInt::from(3)),
        )
        .expect("test operation should succeed");
    solver.add_contains_constraint("haystack".to_string(), "needle".to_string());

    let haystack_bound = solver.get_length_bound("haystack");
    assert!(haystack_bound.min_length >= BigInt::from(3));
}

#[test]
fn test_is_satisfiable() {
    let mut solver = StringConstraintSolver::new();

    solver
        .add_length_constraint(
            "x".to_string(),
            Some(BigInt::from(5)),
            Some(BigInt::from(10)),
        )
        .expect("test operation should succeed");
    assert!(solver.is_satisfiable());

    let mut solver2 = StringConstraintSolver::new();
    solver2
        .add_length_constraint("y".to_string(), Some(BigInt::from(10)), None)
        .expect("test operation should succeed");
    let _ = solver2.add_length_constraint("y".to_string(), None, Some(BigInt::from(5)));
    assert!(!solver2.is_satisfiable());
}
