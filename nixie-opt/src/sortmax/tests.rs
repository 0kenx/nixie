//! `tests`: tests for `sortmax`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(v: u32, neg: bool) -> Lit {
    if neg {
        Lit::neg(Var(v))
    } else {
        Lit::pos(Var(v))
    }
}

#[test]
fn test_sortmax_empty() {
    let mut solver = SortMaxSolver::new();
    solver.add_hard([lit(0, false)]);
    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    assert_eq!(solver.cost(), Weight::zero());
}

#[test]
fn test_sortmax_simple() {
    let mut solver = SortMaxSolver::new();

    // Hard: x0
    solver.add_hard([lit(0, false)]);

    // Soft: ~x0 with weight 1 (cannot be satisfied)
    solver.add_soft_weighted(0, [lit(0, true)], Weight::from(1));

    // Soft: x1 with weight 1 (can be satisfied)
    solver.add_soft_weighted(1, [lit(1, false)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // Cost should be 1 (one soft clause unsatisfied)
    assert_eq!(solver.cost(), Weight::from(1));
}

#[test]
fn test_sortmax_weighted() {
    let mut solver = SortMaxSolver::new();

    // Hard: x0 \/ x1
    solver.add_hard([lit(0, false), lit(1, false)]);

    // Soft: ~x0 with weight 3
    solver.add_soft_weighted(0, [lit(0, true)], Weight::from(3));

    // Soft: ~x1 with weight 1
    solver.add_soft_weighted(1, [lit(1, true)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // Should prefer to violate lower weight constraint
    // Cost should be at least 1
    assert!(solver.cost() >= Weight::from(1));
}

#[test]
fn test_sortmax_all_satisfiable() {
    let mut solver = SortMaxSolver::new();

    // Soft: x0 with weight 1
    solver.add_soft_weighted(0, [lit(0, false)], Weight::from(1));

    // Soft: x1 with weight 2
    solver.add_soft_weighted(1, [lit(1, false)], Weight::from(2));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // All can be satisfied - cost should be 0
    assert_eq!(solver.cost(), Weight::zero());
}

#[test]
fn test_sortmax_unsatisfiable_hard() {
    let mut solver = SortMaxSolver::new();

    // Hard: x0 and ~x0 (contradiction)
    solver.add_hard([lit(0, false)]);
    solver.add_hard([lit(0, true)]);

    solver.add_soft_weighted(0, [lit(1, false)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Err(MaxSatError::Unsatisfiable)));
}

#[test]
fn test_sortmax_multiple_weights() {
    let mut solver = SortMaxSolver::new();

    // Hard: at most one of x0, x1, x2
    solver.add_hard([lit(0, true), lit(1, true)]);
    solver.add_hard([lit(0, true), lit(2, true)]);
    solver.add_hard([lit(1, true), lit(2, true)]);

    // Soft: x0 with weight 2
    solver.add_soft_weighted(0, [lit(0, false)], Weight::from(2));
    // Soft: x1 with weight 2
    solver.add_soft_weighted(1, [lit(1, false)], Weight::from(2));
    // Soft: x2 with weight 1
    solver.add_soft_weighted(2, [lit(2, false)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // Should violate the lower weight constraints
    // At least 2 soft clauses must be violated (total weight >= 2)
    assert!(solver.cost() >= Weight::from(2));
}
