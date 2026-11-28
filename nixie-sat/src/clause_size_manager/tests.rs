//! `tests`: tests for `clause_size_manager`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_size_manager_creation() {
    let manager = ClauseSizeManager::new();
    assert_eq!(manager.current_limit(), 30);
}

#[test]
fn test_should_learn_within_limit() {
    let mut manager = ClauseSizeManager::new();
    assert!(manager.should_learn(20, 5)); // Within limit
    assert!(manager.should_learn(30, 5)); // At limit
}

#[test]
fn test_should_learn_exceeds_limit() {
    let mut manager = ClauseSizeManager::new();
    assert!(!manager.should_learn(50, 5)); // Exceeds limit
    assert_eq!(manager.stats().size_rejected, 1);
}

#[test]
fn test_should_learn_high_quality() {
    let mut manager = ClauseSizeManager::new();
    // High quality clauses (LBD <= 2) always learned
    assert!(manager.should_learn(100, 2));
    assert_eq!(manager.stats().size_rejected, 0);
}

#[test]
fn test_geometric_growth() {
    let mut manager = ClauseSizeManager::new();
    manager.set_strategy(SizeAdjustmentStrategy::Geometric);

    let initial = manager.current_limit();
    // Manually trigger adjustment by setting conflicts
    manager.conflicts_since_adjustment = manager.adjustment_interval;
    manager.adjust_limit(10000);

    assert!(manager.current_limit() > initial);
}

#[test]
fn test_fixed_strategy() {
    let mut manager = ClauseSizeManager::new();
    manager.set_strategy(SizeAdjustmentStrategy::Fixed);

    let initial = manager.current_limit();
    manager.conflicts_since_adjustment = manager.adjustment_interval;
    manager.adjust_limit(10000);

    assert_eq!(manager.current_limit(), initial);
}

#[test]
fn test_adaptive_increase() {
    let mut manager = ClauseSizeManager::new();
    manager.set_strategy(SizeAdjustmentStrategy::Adaptive);

    // Simulate high rejection rate
    for _ in 0..100 {
        manager.should_learn(50, 5); // Will be rejected
    }

    let initial = manager.current_limit();
    manager.conflicts_since_adjustment = manager.adjustment_interval;
    manager.adjust_limit(10000);

    assert!(manager.current_limit() > initial);
}

#[test]
fn test_adaptive_decrease() {
    let mut manager = ClauseSizeManager::new();
    manager.set_strategy(SizeAdjustmentStrategy::Adaptive);

    // Simulate low rejection rate
    for _ in 0..100 {
        manager.should_learn(10, 5); // Will be accepted
    }

    let initial = manager.current_limit();
    manager.conflicts_since_adjustment = manager.adjustment_interval;
    manager.adjust_limit(10000);

    assert!(manager.current_limit() < initial);
}

#[test]
fn test_luby_strategy_available() {
    let mut manager = ClauseSizeManager::new();
    manager.set_strategy(SizeAdjustmentStrategy::Luby);
    manager.conflicts_since_adjustment = manager.adjustment_interval;
    manager.adjust_limit(10000);
    // Just verify it doesn't crash
    assert!(manager.current_limit() > 0);
}

#[test]
fn test_stats_tracking() {
    let mut manager = ClauseSizeManager::new();

    manager.should_learn(20, 5);
    manager.should_learn(50, 5);
    manager.should_learn(15, 5);

    let stats = manager.stats();
    assert_eq!(stats.total_considered, 3);
    assert_eq!(stats.size_rejected, 1); // The 50-literal clause
}
