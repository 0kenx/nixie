//! `tests`: tests for `cce`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::clause::Clause;
use crate::literal::Var;

#[test]
fn test_cce_basic() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    // Add clause: (a v b v c)
    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(0)),
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2)),
        ],
        false,
    ));

    // Add clause: (a v b) - this covers the first clause
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));

    let eliminated = cce.eliminate(&mut db);

    // The first clause should be eliminated
    assert_eq!(eliminated, 1);
    assert_eq!(db.len(), 1);
}

#[test]
fn test_cce_no_coverage() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    // Add clause: (a v b)
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));

    // Add clause: (c v d) - no coverage relationship
    db.add(Clause::new(
        vec![Lit::pos(Var::new(2)), Lit::pos(Var::new(3))],
        false,
    ));

    let eliminated = cce.eliminate(&mut db);

    // No clauses should be eliminated
    assert_eq!(eliminated, 0);
    assert_eq!(db.len(), 2);
}

#[test]
fn test_cce_multiple_covered() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    // Add short clause: (a)
    db.add(Clause::new(vec![Lit::pos(Var::new(0))], false));

    // Add covered clauses
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(2))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(3))],
        false,
    ));

    let eliminated = cce.eliminate(&mut db);

    // Three clauses should be eliminated (all covered by (a))
    assert_eq!(eliminated, 3);
    assert_eq!(db.len(), 1);
}

#[test]
fn test_cce_stats() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![
            Lit::pos(Var::new(0)),
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2)),
        ],
        false,
    ));

    cce.eliminate(&mut db);
    let stats = cce.stats();

    assert_eq!(stats.eliminated, 1);
    assert!(stats.checks > 0);
    assert!(stats.processed > 0);
}

#[test]
fn test_cce_is_covered_by() {
    let mut cce = CoveredClauseElimination::new();

    // (a v b) covers (a v b v c)
    let c1 = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];
    let c2 = vec![
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ];

    assert!(cce.is_covered_by(&c1, &c2));

    // (a v b) does not cover (a v c)
    let c3 = vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(2))];

    assert!(!cce.is_covered_by(&c1, &c3));
}

#[test]
fn test_cce_empty_db() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    let eliminated = cce.eliminate(&mut db);

    assert_eq!(eliminated, 0);
    assert_eq!(db.len(), 0);
}

#[test]
fn test_cce_single_clause() {
    let mut cce = CoveredClauseElimination::new();
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(vec![Lit::pos(Var::new(0))], false));

    let eliminated = cce.eliminate(&mut db);

    assert_eq!(eliminated, 0);
    assert_eq!(db.len(), 1);
}
