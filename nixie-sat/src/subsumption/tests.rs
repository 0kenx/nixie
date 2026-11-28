//! `tests`: tests for `subsumption`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_subsumption_creation() {
    let checker = SubsumptionChecker::new(10);
    assert_eq!(checker.max_check_size, 10);
}

#[test]
fn test_subsumes() {
    let mut checker = SubsumptionChecker::new(20);

    // {x1, x2} subsumes {x1, x2, x3}
    let clause_a = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];
    let clause_b = vec![
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ];

    assert!(checker.subsumes(&clause_a, &clause_b));
    assert!(!checker.subsumes(&clause_b, &clause_a)); // Reverse should be false
}

#[test]
fn test_no_subsumption() {
    let mut checker = SubsumptionChecker::new(20);

    // {x1, x2} does not subsume {x1, x3}
    let clause_a = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];
    let clause_b = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(2))];

    assert!(!checker.subsumes(&clause_a, &clause_b));
}

#[test]
fn test_forward_subsumption() {
    let mut checker = SubsumptionChecker::new(20);
    let mut db = ClauseDatabase::new();

    // Add a learned clause {x1, x2, x3}
    let _old_id = db.add_learned([
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);

    // New clause {x1, x2} should subsume the old one
    let new_clause = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];

    let subsumed = checker.check_forward_subsumption(&new_clause, &db);
    assert_eq!(subsumed.len(), 1);
}

#[test]
fn test_backward_subsumption() {
    let mut checker = SubsumptionChecker::new(20);
    let mut db = ClauseDatabase::new();

    // Add a learned clause {x1, x2}
    let _old_id = db.add_learned([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);

    // New clause {x1, x2, x3} should be subsumed by the old one
    let new_clause = vec![
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ];

    assert!(checker.check_backward_subsumption(&new_clause, &db));
}

#[test]
fn test_stats() {
    let mut checker = SubsumptionChecker::new(20);
    let stats = checker.stats();
    assert_eq!(stats.checks_performed, 0);
    assert_eq!(stats.clauses_subsumed, 0);

    checker.reset_stats();
    let stats = checker.stats();
    assert_eq!(stats.checks_performed, 0);
}
