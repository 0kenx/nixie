//! `tests`: tests for `wmaxsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_soft_clause_creation() {
    let clause = SoftClause::new(vec![1, -2, 3], 5);
    assert_eq!(clause.literals.len(), 3);
    assert_eq!(clause.weight, 5);
}

#[test]
fn test_soft_clause_satisfied() {
    let clause = SoftClause::new(vec![1, 2], 1);
    let mut assignment = HashMap::new();
    assignment.insert(1, true);
    assert!(clause.is_satisfied(&assignment));

    assignment.clear();
    assignment.insert(1, false);
    assignment.insert(2, false);
    assert!(!clause.is_satisfied(&assignment));
}

#[test]
fn test_soft_clause_falsified() {
    let clause = SoftClause::new(vec![1, 2], 1);
    let mut assignment = HashMap::new();
    assignment.insert(1, false);
    assert!(!clause.is_falsified(&assignment)); // 2 is unassigned

    assignment.insert(2, false);
    assert!(clause.is_falsified(&assignment)); // Both false
}

#[test]
fn test_wmaxsat_creation() {
    let solver = WMaxSatSolver::new();
    assert_eq!(solver.num_soft(), 0);
    assert!(solver.cost_bound().is_none());
}

#[test]
fn test_wmaxsat_add_soft() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1, 2], 5));
    solver.add_soft(SoftClause::new(vec![3], 3));

    assert_eq!(solver.num_soft(), 2);
    assert_eq!(solver.stats().total_weight, 8);
}

#[test]
fn test_wmaxsat_cost_bound() {
    let mut solver = WMaxSatSolver::new();
    solver.set_cost_bound(10);
    assert_eq!(solver.cost_bound(), Some(10));
}

#[test]
fn test_wmaxsat_assignment() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1, 2], 5));

    solver.assign(-1, 0);
    solver.assign(-2, 0);

    assert_eq!(solver.current_cost(), 5);
}

#[test]
fn test_wmaxsat_check_within_bound() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 5));
    solver.set_cost_bound(10);

    solver.assign(-1, 0);
    assert_eq!(solver.check(), WMaxSatResult::Sat);
}

#[test]
fn test_wmaxsat_check_exceeds_bound() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 15));
    solver.set_cost_bound(10);

    solver.assign(-1, 0);
    assert_eq!(solver.check(), WMaxSatResult::Unsat);
}

#[test]
fn test_wmaxsat_backtrack() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 5));
    solver.add_soft(SoftClause::new(vec![2], 3));

    solver.assign(-1, 0);
    solver.assign(-2, 1);

    assert_eq!(solver.current_cost(), 8);

    solver.backtrack(0);
    assert_eq!(solver.current_cost(), 5);
}

#[test]
fn test_wmaxsat_get_conflict() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 15));
    solver.set_cost_bound(10);

    solver.assign(-1, 0);
    let conflict = solver.get_conflict();
    assert!(conflict.is_some());
}

#[test]
fn test_wmaxsat_strata() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 5));
    solver.add_soft(SoftClause::new(vec![2], 3));
    solver.add_soft(SoftClause::new(vec![3], 5));
    solver.add_soft(SoftClause::new(vec![4], 1));

    let strata = solver.get_strata();
    assert_eq!(strata, vec![5, 3, 1]);
}

#[test]
fn test_wmaxsat_clauses_in_stratum() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 5));
    solver.add_soft(SoftClause::new(vec![2], 3));
    solver.add_soft(SoftClause::new(vec![3], 5));

    let stratum = solver.clauses_in_stratum(5);
    assert_eq!(stratum.len(), 2);
}

#[test]
fn test_wmaxsat_reset() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1], 5));
    solver.assign(-1, 0);

    assert_eq!(solver.current_cost(), 5);

    solver.reset();
    assert_eq!(solver.current_cost(), 0);
}

#[test]
fn test_wmaxsat_with_relaxation() {
    let mut solver = WMaxSatSolver::new();
    let relax = solver.add_soft_with_relax(SoftClause::new(vec![1], 5));

    assert!(relax >= 1_000_000);
    assert!(solver.soft_clauses()[0].relaxation_lit.is_some());
}

#[test]
fn test_wmaxsat_propagate() {
    let mut solver = WMaxSatSolver::new();
    solver.add_soft(SoftClause::new(vec![1, 2], 15));
    solver.set_cost_bound(10);

    // Assign 1 = false, leaving only 2 unassigned
    solver.assign(-1, 0);

    let props = solver.propagate();
    // Should propagate 2 = true to avoid exceeding bound
    assert_eq!(props.len(), 1);
    assert_eq!(props[0], 2);
}
