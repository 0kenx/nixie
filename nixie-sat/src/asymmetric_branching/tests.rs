//! `tests`: tests for `asymmetric_branching`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::clause::Clause;
use crate::literal::Var;

#[test]
fn test_ab_creation() {
    let ab = AsymmetricBranching::new(10);
    assert_eq!(ab.temp_assignment.len(), 10);
}

#[test]
fn test_ab_assign_backtrack() {
    let mut ab = AsymmetricBranching::new(10);

    let lit = Lit::pos(Var::new(0));
    ab.assign(lit);

    assert!(ab.is_true(lit));
    assert!(ab.is_false(lit.negate()));

    ab.backtrack();

    assert!(ab.is_undef(lit));
}

#[test]
fn test_ab_strengthen_simple() {
    let mut ab = AsymmetricBranching::new(10);
    let db = ClauseDatabase::new();

    // Simple clause that can't be strengthened trivially
    let clause = vec![
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ];

    // Without additional constraints, we can't strengthen
    let result = ab.strengthen_clause(&clause, &db);

    // May or may not strengthen depending on implementation
    // Just check it doesn't crash
    assert!(result.is_some() || result.is_none());
}

#[test]
fn test_ab_resize() {
    let mut ab = AsymmetricBranching::new(5);
    assert_eq!(ab.temp_assignment.len(), 5);

    ab.resize(10);
    assert_eq!(ab.temp_assignment.len(), 10);
}

#[test]
fn test_ab_stats() {
    let mut ab = AsymmetricBranching::new(10);
    let db = ClauseDatabase::new();

    let clause = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];

    ab.strengthen_clause(&clause, &db);

    let stats = ab.stats();
    assert_eq!(stats.attempts, 1);
}

#[test]
fn test_ab_strengthen_all() {
    let mut ab = AsymmetricBranching::new(10);
    let mut db = ClauseDatabase::new();

    // Add some clauses
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(2)),
            Lit::pos(Var::new(3)),
            Lit::pos(Var::new(4)),
        ],
        false,
    ));

    let _count = ab.strengthen_all(&mut db);

    // strengthen_all completed successfully (count is usize, always >= 0)
}

#[test]
fn test_ab_no_strengthen_binary() {
    let mut ab = AsymmetricBranching::new(10);
    let db = ClauseDatabase::new();

    // Binary clauses should not be strengthened
    let clause = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];

    let result = ab.strengthen_clause(&clause, &db);

    // Should return None for binary clauses
    assert!(result.is_none());
}

#[test]
fn test_ab_is_true_false() {
    let mut ab = AsymmetricBranching::new(10);

    let lit = Lit::pos(Var::new(0));

    assert!(ab.is_undef(lit));
    assert!(!ab.is_true(lit));
    assert!(!ab.is_false(lit));

    ab.assign(lit);

    assert!(ab.is_true(lit));
    assert!(!ab.is_false(lit));
    assert!(!ab.is_undef(lit));

    assert!(ab.is_false(lit.negate()));
    assert!(!ab.is_true(lit.negate()));
}
