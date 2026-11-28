//! `tests`: tests for `branch_cut`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_branch_cut_creation() {
    let config = BranchCutConfig::default();
    let var_types = vec![VarType::Integer, VarType::Integer];
    let solver = BranchCutSolver::new(config, var_types);

    assert_eq!(solver.stats().nodes_explored, 0);
}

#[test]
fn test_is_integer_feasible() {
    let config = BranchCutConfig::default();
    let var_types = vec![VarType::Integer, VarType::Continuous];
    let solver = BranchCutSolver::new(config, var_types);

    let mut solution = FxHashMap::default();
    solution.insert(0, BigRational::from_integer(5.into()));
    solution.insert(1, BigRational::new(3.into(), 2.into())); // 1.5 (continuous, OK)

    assert!(solver.is_integer_feasible(&solution));

    // Make first variable fractional
    solution.insert(0, BigRational::new(5.into(), 2.into())); // 2.5 (not integer)
    assert!(!solver.is_integer_feasible(&solution));
}
