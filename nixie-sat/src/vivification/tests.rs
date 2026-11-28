//! `tests`: tests for `vivification`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_vivification_creation() {
    let viv = Vivification::new(10, 1000);
    assert_eq!(viv.stats().clauses_vivified, 0);
}

#[test]
fn test_vivification_stats() {
    let viv = Vivification::new(10, 1000);
    let stats = viv.stats();
    assert_eq!(stats.clauses_vivified, 0);
    assert_eq!(stats.literals_removed, 0);
}

#[test]
fn test_vivification_resize() {
    let mut viv = Vivification::new(10, 1000);
    viv.resize(20);
    assert_eq!(viv.assignment.len(), 20);
}

#[test]
fn test_vivify_binary_clause() {
    let mut viv = Vivification::new(10, 1000);
    let db = ClauseDatabase::new();

    let clause = Clause::new(vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))], false);

    // Binary clauses should not be vivified
    assert!(viv.vivify_clause(&clause, &db).is_none());
}

#[test]
fn test_vivify_clause_basic() {
    let mut viv = Vivification::new(10, 1000);
    let mut db = ClauseDatabase::new();

    // Add a clause that can be strengthened
    // (a ∨ b ∨ c) where we can show that a is redundant
    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(0)),
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2)),
        ],
        false,
    ));

    // This test just checks that vivification runs without errors
    let clause = db
        .get(ClauseId(0))
        .expect("Clause 0 must exist in database");
    let clause = Clause::original(clause.lits.iter().copied());
    let _result = viv.vivify_clause(&clause, &db);
}

#[test]
fn test_vivify_all() {
    let mut viv = Vivification::new(10, 1000);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(0)),
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2)),
        ],
        false,
    ));

    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(3)),
            Lit::pos(Var::new(4)),
            Lit::pos(Var::new(5)),
        ],
        false,
    ));

    let _count = viv.vivify_all(&mut db);
    // Just verify it runs without errors
}

#[test]
fn test_assign_and_value() {
    let mut viv = Vivification::new(10, 1000);

    let lit = Lit::pos(Var::new(0));
    assert_eq!(viv.value(lit), LBool::Undef);

    assert!(viv.assign(lit));
    assert_eq!(viv.value(lit), LBool::True);
    assert_eq!(viv.value(!lit), LBool::False);
}

#[test]
fn test_assign_conflict() {
    let mut viv = Vivification::new(10, 1000);

    let lit = Lit::pos(Var::new(0));
    assert!(viv.assign(lit));

    // Assigning the negation should cause a conflict
    assert!(!viv.assign(!lit));
}

#[test]
fn test_backtrack() {
    let mut viv = Vivification::new(10, 1000);

    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::pos(Var::new(1));

    viv.assign(lit1);
    viv.assign(lit2);

    assert_eq!(viv.value(lit1), LBool::True);
    assert_eq!(viv.value(lit2), LBool::True);

    viv.backtrack_all();

    assert_eq!(viv.value(lit1), LBool::Undef);
    assert_eq!(viv.value(lit2), LBool::Undef);
}

#[test]
fn test_reset_stats() {
    let mut viv = Vivification::new(10, 1000);
    viv.stats.clauses_vivified = 10;
    viv.stats.literals_removed = 20;

    viv.reset_stats();

    assert_eq!(viv.stats().clauses_vivified, 0);
    assert_eq!(viv.stats().literals_removed, 0);
}
