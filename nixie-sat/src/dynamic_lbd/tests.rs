//! `tests`: tests for `dynamic_lbd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_dynamic_lbd_creation() {
    let manager = DynamicLbdManager::new(1000);
    assert_eq!(manager.update_interval, 1000);
    assert_eq!(manager.conflicts, 0);
}

#[test]
fn test_conflict_counter() {
    let mut manager = DynamicLbdManager::new(100);
    manager.on_conflict();
    manager.on_conflict();
    assert_eq!(manager.conflicts, 2);
}

#[test]
fn test_should_update() {
    let mut manager = DynamicLbdManager::new(10);
    assert!(manager.should_update()); // 0 % 10 == 0

    for _ in 0..9 {
        manager.on_conflict();
        assert!(!manager.should_update());
    }

    manager.on_conflict();
    assert!(manager.should_update()); // 10 % 10 == 0
}

#[test]
fn test_compute_lbd() {
    let mut manager = DynamicLbdManager::new(100);
    let lits = vec![
        Lit::pos(Var::new(0)),
        Lit::neg(Var::new(1)),
        Lit::pos(Var::new(2)),
    ];
    let level = vec![0, 1, 2]; // var 0 at level 0, var 1 at level 1, var 2 at level 2

    let lbd = manager.compute_lbd(&lits, &level);
    // Should count levels 1 and 2 (level 0 is not counted)
    assert_eq!(lbd, 2);
}

#[test]
fn test_stats() {
    let manager = DynamicLbdManager::new(100);
    let stats = manager.stats();
    assert_eq!(stats.updates_performed, 0);
    assert_eq!(stats.lbd_improved, 0);
    assert_eq!(stats.tier_promotions, 0);
}

#[test]
fn test_reset_conflicts() {
    let mut manager = DynamicLbdManager::new(100);
    manager.on_conflict();
    manager.on_conflict();
    assert_eq!(manager.conflicts, 2);

    manager.reset_conflicts();
    assert_eq!(manager.conflicts, 0);
}
