//! `tests`: tests for `trail_saving`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_trail_saving_manager_creation() {
    let manager = TrailSavingManager::new();
    assert_eq!(manager.num_trails(), 0);
    assert_eq!(manager.max_trails, 10);
}

#[test]
fn test_record_and_save_trail() {
    let mut manager = TrailSavingManager::new();

    manager.record_decision(Lit::pos(Var::new(0)));
    manager.record_decision(Lit::neg(Var::new(1)));
    manager.save_current_trail(10.0);

    assert_eq!(manager.num_trails(), 1);
    assert_eq!(manager.stats().trails_saved, 1);
}

#[test]
fn test_quality_threshold() {
    let mut manager = TrailSavingManager::new();

    // Low quality trail should not be saved
    manager.record_decision(Lit::pos(Var::new(0)));
    manager.save_current_trail(0.5);
    assert_eq!(manager.num_trails(), 0);

    // High quality trail should be saved
    manager.clear_current_trail();
    manager.record_decision(Lit::pos(Var::new(1)));
    manager.save_current_trail(10.0);
    assert_eq!(manager.num_trails(), 1);
}

#[test]
fn test_max_trails_limit() {
    let mut manager = TrailSavingManager::with_config(3, 1.0);

    // Save 5 trails with different qualities
    for i in 0..5 {
        manager.record_decision(Lit::pos(Var::new(i)));
        manager.save_current_trail((i + 1) as f64);
        manager.clear_current_trail();
    }

    // Should keep only top 3
    assert_eq!(manager.num_trails(), 3);

    // Best quality should be first
    if let Some(best) = manager.get_best_trail() {
        assert_eq!(best.quality, 5.0);
    }
}

#[test]
fn test_get_best_trail() {
    let mut manager = TrailSavingManager::new();

    manager.record_decision(Lit::pos(Var::new(0)));
    manager.save_current_trail(5.0);
    manager.clear_current_trail();

    manager.record_decision(Lit::pos(Var::new(1)));
    manager.save_current_trail(10.0);

    if let Some(best) = manager.get_best_trail() {
        assert_eq!(best.quality, 10.0);
        assert_eq!(manager.stats().trails_reused, 1);
    }
}

#[test]
fn test_trail_use_tracking() {
    let mut manager = TrailSavingManager::new();

    manager.record_decision(Lit::pos(Var::new(0)));
    manager.save_current_trail(5.0);

    if let Some(trail) = manager.get_best_trail() {
        trail.use_count += 1;
        assert_eq!(trail.use_count, 1);
    }

    manager.record_success();
    assert_eq!(manager.stats().successful_applications, 1);
}

#[test]
fn test_prune_trails() {
    let mut manager = TrailSavingManager::new();

    // Add trail with low quality, never used
    manager.record_decision(Lit::pos(Var::new(0)));
    manager.save_current_trail(2.0);
    manager.clear_current_trail();

    // Add trail with high quality
    manager.record_decision(Lit::pos(Var::new(1)));
    manager.save_current_trail(10.0);

    // Prune trails with quality < 5.0 and use_count = 0
    manager.prune_trails(5.0);

    assert_eq!(manager.num_trails(), 1);
    if let Some(trail) = manager.get_best_trail() {
        assert_eq!(trail.quality, 10.0);
    }
}

#[test]
fn test_is_var_in_trails() {
    let mut manager = TrailSavingManager::new();

    manager.record_decision(Lit::pos(Var::new(0)));
    manager.record_decision(Lit::neg(Var::new(1)));
    manager.save_current_trail(5.0);

    assert!(manager.is_var_in_trails(Var::new(0)));
    assert!(manager.is_var_in_trails(Var::new(1)));
    assert!(!manager.is_var_in_trails(Var::new(2)));
}

#[test]
fn test_clear() {
    let mut manager = TrailSavingManager::new();

    manager.record_decision(Lit::pos(Var::new(0)));
    manager.save_current_trail(5.0);

    manager.clear();

    assert_eq!(manager.num_trails(), 0);
    assert!(manager.current_trail.is_empty());
}

#[test]
fn test_empty_trail_not_saved() {
    let mut manager = TrailSavingManager::new();

    // Try to save empty trail
    manager.save_current_trail(10.0);

    assert_eq!(manager.num_trails(), 0);
}
