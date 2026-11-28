//! `tests`: tests for `simplex_simd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simplex_basic() {
    // Maximize: 3x + 2y
    // Subject to: x + y <= 4, 2x + y <= 5, x, y >= 0
    let constraints = vec![vec![1.0, 1.0], vec![2.0, 1.0]];
    let objective = vec![3.0, 2.0];
    let rhs = vec![4.0, 5.0];

    let result = simd_simplex_solve(constraints, objective, rhs, 100).expect("simplex failed");

    assert!(result.iterations > 0);
    assert!(result.objective_value > 0.0);
}

#[test]
fn test_simplex_unbounded() {
    // Maximize: x + y
    // Subject to: -x + y <= 1
    let constraints = vec![vec![-1.0, 1.0]];
    let objective = vec![1.0, 1.0];
    let rhs = vec![1.0];

    let result = simd_simplex_solve(constraints, objective, rhs, 100);

    assert!(result.is_err());
}

#[test]
fn test_tableau_creation() {
    let constraints = vec![vec![1.0, 1.0]];
    let objective = vec![1.0, 1.0];
    let rhs = vec![5.0];

    let tableau = SimplexTableau::new(constraints, objective, rhs);

    assert_eq!(tableau.num_vars, 2);
    assert_eq!(tableau.num_constraints, 1);
    assert_eq!(tableau.basis.len(), 1);
}
