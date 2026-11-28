//! `tests`: tests for `distillation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_distillation_stats() {
    let distill = Distillation::new(10);
    let stats = distill.stats();
    assert_eq!(stats.clauses_distilled, 0);
    assert_eq!(stats.literals_removed, 0);
}

#[test]
fn test_distillation_binary_clause() {
    let mut distill = Distillation::new(10);
    let mut db = ClauseDatabase::new();
    let mut trail = Trail::new(10);
    let mut watches = WatchLists::new(10);
    let assignment = vec![LBool::Undef; 10];

    // Add a binary clause - should not be distilled
    let clause_id = db.add_learned([Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);

    let result = distill.distill_clause(clause_id, &mut db, &mut trail, &mut watches, &assignment);
    assert!(!result); // Binary clauses are not distilled
}
