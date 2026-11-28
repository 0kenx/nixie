//! `tests`: tests for `pb`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_weighted_literal() {
    let lit = TermId::new(1);
    let wl = WeightedLiteral::new(lit, 5);
    assert_eq!(wl.lit, lit);
    assert_eq!(wl.weight, 5);
}

#[test]
fn test_cardinality_constraint() {
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = PbConstraint::cardinality(0, lits, 2);

    assert_eq!(constraint.kind, PbConstraintKind::Cardinality);
    assert_eq!(constraint.k, 2);
    assert_eq!(constraint.lits.len(), 3);
    assert!(constraint.lits.iter().all(|wl| wl.weight == 1));
}

#[test]
fn test_pb_constraint() {
    let lits = vec![
        WeightedLiteral::new(TermId::new(1), 3),
        WeightedLiteral::new(TermId::new(2), 2),
        WeightedLiteral::new(TermId::new(3), 1),
    ];
    let constraint = PbConstraint::pseudo_boolean(0, lits, 5);

    assert_eq!(constraint.kind, PbConstraintKind::PseudoBoolean);
    assert_eq!(constraint.k, 5);
}

#[test]
fn test_normalize() {
    let lits = vec![
        WeightedLiteral::new(TermId::new(1), 3),
        WeightedLiteral::new(TermId::new(1), 2), // Duplicate
        WeightedLiteral::new(TermId::new(2), 1),
    ];
    let mut constraint = PbConstraint::pseudo_boolean(0, lits, 5);
    constraint.normalize();

    // Should combine duplicate weights: 3 + 2 = 5
    assert_eq!(constraint.lits.len(), 2);
    let lit1_weight = constraint
        .lits
        .iter()
        .find(|wl| wl.lit == TermId::new(1))
        .map(|wl| wl.weight);
    assert_eq!(lit1_weight, Some(5));
}

#[test]
fn test_slack() {
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = PbConstraint::cardinality(0, lits, 2);
    // Total = 3, k = 2, slack = 1
    assert_eq!(constraint.slack(), 1);
}

#[test]
fn test_trivial_constraint() {
    let lits = vec![TermId::new(1)];
    let constraint = PbConstraint::cardinality(0, lits, 0);
    assert!(constraint.is_trivial());
}

#[test]
fn test_unsat_constraint() {
    let lits = vec![TermId::new(1), TermId::new(2)];
    let constraint = PbConstraint::cardinality(0, lits, 5); // Impossible: 2 < 5
    assert!(constraint.is_unsat());
}

#[test]
fn test_solver_creation() {
    let solver = PbSolver::new();
    assert_eq!(solver.num_constraints(), 0);
    assert_eq!(solver.stats().num_card, 0);
}

#[test]
fn test_add_cardinality() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = solver.add_cardinality(lits, 2);

    assert_eq!(solver.num_constraints(), 1);
    assert_eq!(solver.stats().num_card, 1);

    let constraint = solver.get_constraint(id).expect("constraint exists");
    assert_eq!(constraint.kind, PbConstraintKind::Cardinality);
}

#[test]
fn test_add_pb_constraint() {
    let mut solver = PbSolver::new();
    let lits = vec![
        WeightedLiteral::new(TermId::new(1), 3),
        WeightedLiteral::new(TermId::new(2), 2),
    ];
    let id = solver.add_pb_constraint(lits, 4);

    assert_eq!(solver.num_constraints(), 1);
    assert_eq!(solver.stats().num_pb, 1);

    let constraint = solver.get_constraint(id).expect("constraint exists");
    assert_eq!(constraint.kind, PbConstraintKind::PseudoBoolean);
}

#[test]
fn test_assign_and_check() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = solver.add_cardinality(lits, 2);

    // Assign x1=true, x2=true, x3=false
    solver.assign(TermId::new(1), true);
    solver.assign(TermId::new(2), true);
    solver.assign(TermId::new(3), false);

    // Should be satisfied (2 >= 2)
    assert_eq!(solver.is_satisfied(id), Some(true));
}

#[test]
fn test_unsatisfied_constraint() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = solver.add_cardinality(lits, 2);

    // Assign all to false
    solver.assign(TermId::new(1), false);
    solver.assign(TermId::new(2), false);
    solver.assign(TermId::new(3), false);

    // Should be unsatisfied (0 < 2)
    assert_eq!(solver.is_satisfied(id), Some(false));
}

#[test]
fn test_propagate() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    solver.add_cardinality(lits, 3);

    // All three must be true
    let propagated = solver.propagate();

    assert_eq!(propagated.len(), 3);
    assert_eq!(solver.stats().num_propagations, 3);
}

#[test]
fn test_check_conflicts() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2)];
    solver.add_cardinality(lits.clone(), 3); // Impossible: 2 < 3

    // Assign both to false
    solver.assign(TermId::new(1), false);
    solver.assign(TermId::new(2), false);

    let conflicts = solver.check_conflicts();
    assert!(!conflicts.is_empty());
    assert_eq!(solver.stats().num_conflicts, 1);
}

#[test]
fn test_push_pop() {
    let mut solver = PbSolver::new();

    solver.push();
    solver.assign(TermId::new(1), true);
    assert_eq!(solver.get_assignment(TermId::new(1)), Some(true));

    solver.pop(1);
    assert_eq!(solver.get_assignment(TermId::new(1)), None);
}

#[test]
fn test_reset() {
    let mut solver = PbSolver::new();
    let lits = vec![TermId::new(1), TermId::new(2)];
    solver.add_cardinality(lits, 1);
    solver.assign(TermId::new(1), true);

    solver.reset();

    assert_eq!(solver.num_constraints(), 0);
    assert_eq!(solver.get_assignment(TermId::new(1)), None);
}
