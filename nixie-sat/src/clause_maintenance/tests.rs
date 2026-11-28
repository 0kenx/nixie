//! `tests`: tests for `clause_maintenance`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::clause::Clause;
use crate::literal::{Lit, Var};

#[test]
fn test_maintenance_stats() {
    let mut maintenance = ClauseMaintenance::new();
    maintenance.stats.operations = 10;
    maintenance.stats.duplicates_removed = 5;

    let stats = maintenance.stats();
    assert_eq!(stats.operations, 10);
    assert_eq!(stats.duplicates_removed, 5);
}

#[test]
fn test_tier_optimization() {
    let mut maintenance = ClauseMaintenance::new();
    let mut db = ClauseDatabase::new();
    let id = db.add_learned([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);

    db.bump_usage(id);
    db.bump_usage(id);
    db.bump_usage(id);
    db.set_lbd(id, 3);

    maintenance.optimize_tier(id, &mut db);

    // Should be promoted from Local to Mid
    assert_eq!(db.get(id).expect("clause").tier, ClauseTier::Mid);
    assert_eq!(maintenance.stats.tier_promotions, 1);
}

#[test]
fn test_clause_strengthening() {
    let maintenance = ClauseMaintenance::new();
    let mut db = ClauseDatabase::new();
    let id = db.add_learned([
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);

    let mut assignments = vec![LBool::Undef; 3];
    assignments[1] = LBool::False; // Var(1) is false

    // Lit::pos(Var(1)) should be removed since Var(1) is false
    let modified = maintenance.strengthen_clause(id, &mut db, &assignments);
    assert!(modified);
    assert_eq!(db.get(id).expect("clause").lits.len(), 2);
}

#[test]
fn test_deletion_selection() {
    let mut db = ClauseDatabase::new();
    let maintenance = ClauseMaintenance::new();

    // Add some learned clauses with different properties
    let mut c1 = Clause::learned([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    c1.activity = 0.1; // Low activity
    c1.lbd = 10; // High LBD
    let _id1 = db.add(c1);

    let mut c2 = Clause::learned([Lit::pos(Var::new(2)), Lit::pos(Var::new(3))]);
    c2.activity = 0.9; // High activity
    c2.lbd = 2; // Low LBD
    c2.promote_to_core(); // Protected
    let _id2 = db.add(c2);

    let to_delete = maintenance.select_clauses_for_deletion(&db, 1);

    // Should select c1 for deletion (low activity, high LBD, not protected)
    assert_eq!(to_delete.len(), 1);
}
