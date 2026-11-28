//! `tests`: tests for `stabilization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_stabilization_basic() {
    let config = StabilizationConfig::default_config();
    let manager = StabilizationManager::new(config);

    assert_eq!(manager.mode(), SearchMode::Focused);
}

#[test]
fn test_mode_switching() {
    let config = StabilizationConfig {
        focused_conflicts: 10,
        diversification_conflicts: 5,
        ..StabilizationConfig::default_config()
    };

    let mut manager = StabilizationManager::new(config);

    // Start in focused mode
    assert_eq!(manager.mode(), SearchMode::Focused);

    // After 10 conflicts, should switch to diversification
    for _ in 0..10 {
        manager.on_conflict();
    }
    assert_eq!(manager.mode(), SearchMode::Diversification);

    // After 5 more conflicts, should switch back to focused
    for _ in 0..5 {
        manager.on_conflict();
    }
    assert_eq!(manager.mode(), SearchMode::Focused);
}

#[test]
fn test_phase_weight() {
    let config = StabilizationConfig::default_config();
    let manager = StabilizationManager::new(config.clone());

    assert_eq!(manager.phase_weight(), config.focused_phase_weight);

    let mut manager = StabilizationManager::new(config.clone());
    manager.force_mode(SearchMode::Diversification);
    assert_eq!(manager.phase_weight(), config.diversification_phase_weight);
}

#[test]
fn test_stats() {
    let mut config = StabilizationConfig::default_config();
    config.focused_conflicts = 5;
    let mut manager = StabilizationManager::new(config);

    for _ in 0..10 {
        manager.on_conflict();
    }

    let stats = manager.stats();
    assert!(stats.num_switches > 0);
    assert!(stats.total_focused_conflicts > 0);
}

#[test]
fn test_progress_tracking() {
    let config = StabilizationConfig::default_config();
    let mut manager = StabilizationManager::new(config);

    manager.record_progress(0.5);
    assert_eq!(manager.progress_score, 0.5);

    manager.record_progress(0.8);
    assert_eq!(manager.progress_score, 0.8);
}
