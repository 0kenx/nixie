//! `tests`: tests for `drat_inprocessing`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_drat_inprocessor_creation() {
    let inprocessor = DratInprocessor::default();
    assert_eq!(inprocessor.stats().rounds, 0);
}

#[test]
fn test_subsumes() {
    let v0 = Var(0);
    let v1 = Var(1);

    let clause1 = vec![Lit::pos(v0)];
    let clause2 = vec![Lit::pos(v0), Lit::pos(v1)];

    assert!(DratInprocessor::subsumes(&clause1, &clause2));
    assert!(!DratInprocessor::subsumes(&clause2, &clause1));
}

#[test]
fn test_subsumes_equal() {
    let v0 = Var(0);
    let v1 = Var(1);

    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let clause2 = vec![Lit::pos(v0), Lit::pos(v1)];

    assert!(DratInprocessor::subsumes(&clause1, &clause2));
    assert!(DratInprocessor::subsumes(&clause2, &clause1));
}

#[test]
fn test_resolve() {
    let v0 = Var(0);
    let v1 = Var(1);

    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let clause2 = vec![Lit::neg(v0)];

    let resolvent = DratInprocessor::resolve(&clause1, &clause2, v0);
    assert_eq!(resolvent.len(), 1);
    assert!(resolvent.contains(&Lit::pos(v1)));
}

#[test]
fn test_is_tautology() {
    let v0 = Var(0);
    let v1 = Var(1);

    let tautology = vec![Lit::pos(v0), Lit::neg(v0), Lit::pos(v1)];
    let non_tautology = vec![Lit::pos(v0), Lit::pos(v1)];

    assert!(DratInprocessor::is_tautology(&tautology));
    assert!(!DratInprocessor::is_tautology(&non_tautology));
}

#[test]
fn test_config_default() {
    let config = DratInprocessingConfig::default();
    assert!(config.enable_subsumption);
    assert!(config.enable_variable_elimination);
    assert!(config.enable_blocked_clause_elimination);
}

#[test]
fn test_stats_display() {
    let stats = DratInprocessingStats {
        clauses_eliminated: 10,
        variables_eliminated: 2,
        subsumptions: 5,
        blocked_clauses_eliminated: 3,
        proof_steps: 20,
        rounds: 1,
    };

    let display = stats.display();
    assert!(display.contains("10"));
    assert!(display.contains("2"));
    assert!(display.contains("5"));
}

#[test]
fn test_clear() {
    let mut inprocessor = DratInprocessor::default();
    inprocessor.stats.rounds = 5;
    inprocessor.eliminated_vars.insert(Var(0));

    inprocessor.clear();

    assert_eq!(inprocessor.stats.rounds, 0);
    assert!(inprocessor.eliminated_vars.is_empty());
}
