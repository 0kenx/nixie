//! `tests`: tests for `variable_elimination`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_variable_eliminator_creation() {
    let config = EliminationConfig::default();
    let eliminator = VariableEliminator::new(config);

    assert_eq!(eliminator.stats.vars_eliminated, 0);
}

#[test]
fn test_elimination_cost() {
    let config = EliminationConfig::default();
    let eliminator = VariableEliminator::new(config);

    let clauses = vec![
        Clause::new(vec![Lit::pos(Var(0))], false),
        Clause::new(vec![Lit::neg(Var(0))], false),
    ];

    let occurrence_map = eliminator.build_occurrence_map(&clauses);
    let cost = eliminator.elimination_cost(Var(0), &clauses, &occurrence_map);

    // Cost = (1 × 1) - 2 = -1
    assert_eq!(cost, -1.0);
}

#[test]
fn test_resolution() {
    let config = EliminationConfig::default();
    let eliminator = VariableEliminator::new(config);

    let c1 = Clause::new(vec![Lit::pos(Var(0)), Lit::pos(Var(1))], false);
    let c2 = Clause::new(vec![Lit::neg(Var(0)), Lit::pos(Var(2))], false);

    let resolvent = eliminator
        .resolve(&c1, &c2, Var(0))
        .expect("resolution failed");

    // Should get (v1 ∨ v2)
    assert_eq!(resolvent.lits.len(), 2);
}

#[test]
fn test_is_tautology() {
    let config = EliminationConfig::default();
    let eliminator = VariableEliminator::new(config);

    let taut = Clause::new(vec![Lit::pos(Var(0)), Lit::neg(Var(0))], false);

    assert!(eliminator.is_tautology(&taut));

    let non_taut = Clause::new(vec![Lit::pos(Var(0)), Lit::pos(Var(1))], false);

    assert!(!eliminator.is_tautology(&non_taut));
}
