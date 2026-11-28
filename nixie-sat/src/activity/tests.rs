//! `tests`: tests for `activity`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_variable_activity_manager_creation() {
    let manager = VariableActivityManager::new();
    assert_eq!(manager.decay, 0.95);
    assert_eq!(manager.increment, 1.0);
}

#[test]
fn test_bump_variable() {
    let mut manager = VariableActivityManager::new();
    manager.resize(10);

    manager.bump(Var::new(0));
    assert_eq!(manager.activity(Var::new(0)), 1.0);

    manager.bump(Var::new(0));
    assert_eq!(manager.activity(Var::new(0)), 2.0);
}

#[test]
fn test_decay_variable() {
    let mut manager = VariableActivityManager::with_decay(0.5);
    manager.resize(10);

    manager.bump(Var::new(0));
    let initial_activity = manager.activity(Var::new(0));

    manager.decay();
    manager.bump(Var::new(1));

    // After decay, new bumps should have higher increment
    assert!(manager.activity(Var::new(1)) > initial_activity);
    assert_eq!(manager.stats().total_decays, 1);
}

#[test]
fn test_rescale_variable() {
    let mut manager = VariableActivityManager::new();
    manager.resize(10);
    manager.rescale_threshold = 10.0; // Low threshold for testing

    // Bump until rescale
    for _ in 0..20 {
        manager.bump(Var::new(0));
    }

    // Should have rescaled
    assert!(manager.stats().rescales > 0);
    assert!(manager.activity(Var::new(0)) < 100.0);
}

#[test]
fn test_set_activity() {
    let mut manager = VariableActivityManager::new();
    manager.resize(10);

    manager.set_activity(Var::new(0), 42.0);
    assert_eq!(manager.activity(Var::new(0)), 42.0);
}

#[test]
fn test_reset_variable() {
    let mut manager = VariableActivityManager::new();
    manager.resize(10);

    manager.bump(Var::new(0));
    manager.decay();

    manager.reset();

    assert_eq!(manager.activity(Var::new(0)), 0.0);
    assert_eq!(manager.increment, 1.0);
    assert_eq!(manager.stats().total_bumps, 0);
}

#[test]
fn test_clause_activity_manager_creation() {
    let manager = ClauseActivityManager::new();
    assert_eq!(manager.decay, 0.999);
}

#[test]
fn test_bump_clause() {
    let mut manager = ClauseActivityManager::new();

    manager.bump(ClauseId(0));
    assert_eq!(manager.activity(ClauseId(0)), 1.0);

    manager.bump(ClauseId(0));
    assert_eq!(manager.activity(ClauseId(0)), 2.0);
}

#[test]
fn test_decay_clause() {
    let mut manager = ClauseActivityManager::with_decay(0.5);

    manager.bump(ClauseId(0));
    manager.decay();
    manager.bump(ClauseId(1));

    assert!(manager.activity(ClauseId(1)) > manager.activity(ClauseId(0)));
}

#[test]
fn test_clause_rescale() {
    let mut manager = ClauseActivityManager::new();
    manager.rescale_threshold = 5.0;

    for _ in 0..10 {
        manager.bump(ClauseId(0));
    }

    assert!(manager.stats().rescales > 0);
}

#[test]
fn test_reset_clause() {
    let mut manager = ClauseActivityManager::new();

    manager.bump(ClauseId(0));
    manager.reset();

    assert_eq!(manager.activity(ClauseId(0)), 0.0);
    assert_eq!(manager.increment, 1.0);
}
