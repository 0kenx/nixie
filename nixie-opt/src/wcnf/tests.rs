//! `tests`: tests for `wcnf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parse_simple_wcnf() {
    let input = r#"c Simple WCNF instance
p wcnf 3 4 10
10 1 2 0
10 -1 3 0
5 1 0
3 -2 -3 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    assert_eq!(instance.num_vars, 3);
    assert_eq!(instance.num_clauses, 4);
    assert_eq!(instance.top_weight, Weight::from(10));
    assert_eq!(instance.hard_clauses.len(), 2);
    assert_eq!(instance.soft_clauses.len(), 2);
}

#[test]
fn test_parse_infinite_top() {
    let input = r#"p wcnf 2 3 h
h 1 2 0
5 1 0
3 -1 -2 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    assert_eq!(instance.num_vars, 2);
    assert_eq!(instance.top_weight, Weight::Infinite);
    assert_eq!(instance.hard_clauses.len(), 1);
    assert_eq!(instance.soft_clauses.len(), 2);
}

#[test]
fn test_parse_large_top_as_infinite() {
    let input = format!("p wcnf 2 2 {}\n{} 1 0\n5 -1 0\n", u64::MAX, u64::MAX);

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    assert_eq!(instance.top_weight, Weight::Infinite);
    assert_eq!(instance.hard_clauses.len(), 1);
    assert_eq!(instance.soft_clauses.len(), 1);
}

#[test]
fn test_parse_with_comments() {
    let input = r#"c This is a comment
c Another comment
p wcnf 2 2 10
c Comment in the middle
10 1 2 0
5 -1 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    assert_eq!(instance.num_vars, 2);
    assert_eq!(instance.hard_clauses.len(), 1);
    assert_eq!(instance.soft_clauses.len(), 1);
}

#[test]
fn test_parse_empty_clauses() {
    let input = r#"p wcnf 1 2 10
10 0
5 1 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    assert_eq!(instance.hard_clauses.len(), 1);
    assert_eq!(instance.hard_clauses[0].len(), 0); // Empty clause
    assert_eq!(instance.soft_clauses.len(), 1);
}

#[test]
fn test_load_into_solver() {
    let input = r#"p wcnf 3 3 10
10 1 2 0
5 1 0
3 -2 -3 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    let mut solver = MaxSatSolver::new();
    instance.load_into_solver(&mut solver);

    // Solver should have the clauses loaded
    // We can't directly check the internal state, but we can solve
    let result = solver.solve();
    assert!(result.is_ok());
}

#[test]
fn test_to_solver() {
    let input = r#"p wcnf 2 2 10
10 1 0
5 -1 0
"#;

    let instance = WcnfInstance::parse(input.as_bytes()).expect("test operation should succeed");
    let mut solver = instance.to_solver();
    let result = solver.solve();
    assert!(result.is_ok());
}

#[test]
fn test_parse_missing_problem() {
    let input = "5 1 0\n";
    let result = WcnfInstance::parse(input.as_bytes());
    assert!(matches!(result, Err(WcnfError::MissingProblem)));
}

#[test]
fn test_parse_invalid_problem_line() {
    let input = "p wcnf 2\n";
    let result = WcnfInstance::parse(input.as_bytes());
    assert!(matches!(result, Err(WcnfError::InvalidFormat(_))));
}
