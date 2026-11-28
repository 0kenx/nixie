//! `tests`: tests for `lookahead`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::clause::Clause;

#[test]
fn test_lookahead_creation() {
    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    assert_eq!(la.stats().selections, 0);
}

#[test]
fn test_moms_k_parameter() {
    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS).with_moms_k(0.7);
    assert_eq!(la.moms_k, 0.7);
}

#[test]
fn test_moms_k_clamping() {
    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS).with_moms_k(1.5);
    assert_eq!(la.moms_k, 1.0);

    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS).with_moms_k(-0.5);
    assert_eq!(la.moms_k, 0.0);
}

#[test]
fn test_set_heuristic() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    la.set_heuristic(LookaheadHeuristic::JeroslowWang);
    assert_eq!(la.heuristic, LookaheadHeuristic::JeroslowWang);
}

#[test]
fn test_select_variable_moms() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::neg(Var::new(1)), Lit::pos(Var::new(2))],
        false,
    ));

    let assignment = vec![LBool::Undef; 3];
    let var = la.select_variable(&db, &assignment, 3);

    assert!(var.is_some());
    assert_eq!(la.stats().selections, 1);
}

#[test]
fn test_select_variable_jeroslow_wang() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::JeroslowWang);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::neg(Var::new(1)), Lit::pos(Var::new(2))],
        false,
    ));

    let assignment = vec![LBool::Undef; 3];
    let var = la.select_variable(&db, &assignment, 3);

    assert!(var.is_some());
}

#[test]
fn test_select_variable_dlcs() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::DLCS);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::neg(Var::new(1)), Lit::pos(Var::new(2))],
        false,
    ));

    let assignment = vec![LBool::Undef; 3];
    let var = la.select_variable(&db, &assignment, 3);

    assert!(var.is_some());
}

#[test]
fn test_select_variable_all_assigned() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));

    let assignment = vec![LBool::True; 2];
    let var = la.select_variable(&db, &assignment, 2);

    assert!(var.is_none());
}

#[test]
fn test_select_polarity() {
    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(2))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::neg(Var::new(0)), Lit::pos(Var::new(3))],
        false,
    ));

    let assignment = vec![LBool::Undef; 4];
    let polarity = la.select_polarity(Var::new(0), &db, &assignment);

    // Var 0 appears positive twice and negative once, so should prefer positive
    assert!(polarity);
}

#[test]
fn test_find_min_clause_size() {
    let la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![
            Lit::neg(Var::new(1)),
            Lit::pos(Var::new(2)),
            Lit::pos(Var::new(3)),
        ],
        false,
    ));

    let assignment = vec![LBool::Undef; 4];
    let min_size = la.find_min_clause_size(&db, &assignment);

    assert_eq!(min_size, Some(2));
}

#[test]
fn test_reset_stats() {
    let mut la = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    la.stats.selections = 10;
    la.stats.score_computations = 20;

    la.reset_stats();

    assert_eq!(la.stats().selections, 0);
    assert_eq!(la.stats().score_computations, 0);
}

#[test]
fn test_multiple_heuristics() {
    let mut db = ClauseDatabase::new();

    db.add(Clause::new(
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))],
        false,
    ));
    db.add(Clause::new(
        vec![Lit::neg(Var::new(1)), Lit::pos(Var::new(2))],
        false,
    ));

    let assignment = vec![LBool::Undef; 3];

    let mut la_moms = LookaheadBranching::new(LookaheadHeuristic::MOMS);
    let var_moms = la_moms.select_variable(&db, &assignment, 3);
    assert!(var_moms.is_some());

    let mut la_jw = LookaheadBranching::new(LookaheadHeuristic::JeroslowWang);
    let var_jw = la_jw.select_variable(&db, &assignment, 3);
    assert!(var_jw.is_some());

    let mut la_dlcs = LookaheadBranching::new(LookaheadHeuristic::DLCS);
    let var_dlcs = la_dlcs.select_variable(&db, &assignment, 3);
    assert!(var_dlcs.is_some());
}
