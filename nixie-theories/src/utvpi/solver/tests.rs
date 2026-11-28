//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn r(n: i64) -> Rational64 {
    Rational64::from_integer(n)
}

#[test]
fn test_solver_creation() {
    let solver = UtvpiSolver::new(true);
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.num_constraints(), 0);
}

#[test]
fn test_satisfiable_diff() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x - y ≤ 5 and y - x ≤ 3
    solver.add_diff(x, y, r(5), origin);
    solver.add_diff(y, x, r(3), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_satisfiable_sum() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x + y ≤ 10
    solver.add_sum(x, y, r(10), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_unsatisfiable_diff() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x - y ≤ -1 and y - x ≤ -1
    // This means x < y and y < x, contradiction
    solver.add_diff(x, y, r(-1), origin);
    solver.add_diff(y, x, r(-1), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Conflict(_)));
}

#[test]
fn test_unsatisfiable_sum() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x + y ≤ -1 and -x - y ≤ -1
    // This means x + y ≤ -1 and x + y ≥ 1, contradiction
    solver.add_sum(x, y, r(-1), origin);
    solver.add_neg_sum(x, y, r(-1), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Conflict(_)));
}

#[test]
fn test_bounds() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));

    // x ≤ 10 and x ≥ 5 (i.e., -x ≤ -5)
    solver.add_upper(x, r(10), origin);
    solver.add_lower(x, r(-5), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_unsatisfiable_bounds() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));

    // x ≤ 5 and x ≥ 10 (i.e., -x ≤ -10)
    solver.add_upper(x, r(5), origin);
    solver.add_lower(x, r(-10), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Conflict(_)));
}

#[test]
fn test_model_extraction() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x - y ≤ 5
    solver.add_diff(x, y, r(5), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));

    let model = solver.get_model();
    assert!(!model.is_empty());
}

#[test]
fn test_push_pop() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // Level 0: x - y ≤ 5
    solver.add_diff(x, y, r(5), origin);
    assert_eq!(solver.check(), UtvpiResult::Ok);

    solver.push();
    assert_eq!(solver.current_level(), 1);

    // Level 1: y - x ≤ -10 (would make x - y ≥ 10, conflict with ≤ 5)
    solver.add_diff(y, x, r(-10), origin);
    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Conflict(_)));

    // Pop back to level 0
    solver.pop(1);
    assert_eq!(solver.current_level(), 0);

    // Should be satisfiable again
    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_reset() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    solver.add_upper(x, r(5), origin);

    solver.reset();

    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.num_constraints(), 0);
}

#[test]
fn test_triangle() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));
    let z = solver.get_or_create_var(TermId::from(3u32));

    // x - y ≤ 3
    // y - z ≤ 2
    // z - x ≤ 1
    // Sum: 0 ≤ 6 (satisfiable)
    solver.add_diff(x, y, r(3), origin);
    solver.add_diff(y, z, r(2), origin);
    solver.add_diff(z, x, r(1), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_negative_triangle() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));
    let z = solver.get_or_create_var(TermId::from(3u32));

    // x - y ≤ -1
    // y - z ≤ -1
    // z - x ≤ -1
    // Sum: 0 ≤ -3 (unsatisfiable - negative cycle)
    solver.add_diff(x, y, r(-1), origin);
    solver.add_diff(y, z, r(-1), origin);
    solver.add_diff(z, x, r(-1), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Conflict(_)));
}

#[test]
fn test_mixed_constraints() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    // x - y ≤ 5 (difference)
    // x + y ≤ 10 (sum)
    // x ≤ 8 (upper bound)
    solver.add_diff(x, y, r(5), origin);
    solver.add_sum(x, y, r(10), origin);
    solver.add_upper(x, r(8), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_bounds_extraction() {
    let mut solver = UtvpiSolver::new(true);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));

    // x ≤ 10
    solver.add_upper(x, r(10), origin);
    // x ≥ 3 (i.e., -x ≤ -3)
    solver.add_lower(x, r(-3), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));

    // Check bounds
    if let Some(upper) = solver.get_upper_bound(x) {
        assert!(upper <= r(10));
    }
    if let Some(lower) = solver.get_lower_bound(x) {
        assert!(lower >= r(3));
    }
}

#[test]
fn test_spfa_mode() {
    let config = UtvpiConfig {
        use_spfa: true,
        ..Default::default()
    };
    let mut solver = UtvpiSolver::with_config(true, config);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    solver.add_diff(x, y, r(5), origin);
    solver.add_diff(y, x, r(3), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}

#[test]
fn test_bellman_ford_mode() {
    let config = UtvpiConfig {
        use_spfa: false,
        ..Default::default()
    };
    let mut solver = UtvpiSolver::with_config(true, config);
    let origin = TermId::from(100u32);

    let x = solver.get_or_create_var(TermId::from(1u32));
    let y = solver.get_or_create_var(TermId::from(2u32));

    solver.add_diff(x, y, r(5), origin);
    solver.add_diff(y, x, r(3), origin);

    let result = solver.check();
    assert!(matches!(result, UtvpiResult::Ok));
}
