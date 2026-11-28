//! `tests`: tests for `chronological_backtrack`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_chrono_config_default() {
    let config = ChronoBacktrackConfig::default();
    assert!(config.enabled);
    assert_eq!(config.min_distance, 10);
    assert_eq!(config.max_lbd, 6);
}

#[test]
fn test_chrono_engine_creation() {
    let engine = ChronoBacktrackEngine::new();
    assert_eq!(engine.stats().chrono_backtracks, 0);
    assert_eq!(engine.stats().nonchrono_backjumps, 0);
}

#[test]
fn test_disabled_always_nonchrono() {
    let config = ChronoBacktrackConfig {
        enabled: false,
        ..Default::default()
    };
    let mut engine = ChronoBacktrackEngine::with_config(config);

    let decision = engine.decide_backtrack(100, 50, 3);

    match decision {
        BacktrackDecision::NonChronological { target_level } => {
            assert_eq!(target_level, 50);
        }
        _ => panic!("Expected non-chronological backtrack"),
    }

    assert_eq!(engine.stats().nonchrono_backjumps, 1);
    assert_eq!(engine.stats().chrono_backtracks, 0);
}

#[test]
fn test_small_distance_nonchrono() {
    let mut engine = ChronoBacktrackEngine::new();

    // Distance = 5, but min_distance = 10
    let decision = engine.decide_backtrack(20, 15, 3);

    match decision {
        BacktrackDecision::NonChronological { target_level } => {
            assert_eq!(target_level, 15);
        }
        _ => panic!("Expected non-chronological backtrack"),
    }
}

#[test]
fn test_high_lbd_nonchrono() {
    let mut engine = ChronoBacktrackEngine::new();

    // High LBD (bad clause) -> non-chronological
    let decision = engine.decide_backtrack(100, 50, 20);

    match decision {
        BacktrackDecision::NonChronological { .. } => {}
        _ => panic!("Expected non-chronological backtrack for high LBD"),
    }
}

#[test]
fn test_good_conditions_chrono() {
    let mut engine = ChronoBacktrackEngine::new();

    // Distance=50 (>= 10), LBD=3 (<= 6) -> chronological
    let decision = engine.decide_backtrack(100, 50, 3);

    if let BacktrackDecision::Chronological { target_level } = decision {
        // Should backtrack chronologically
        assert!(target_level >= 50);
        assert!(target_level < 100);
    }

    assert!(engine.stats().chrono_backtracks > 0);
}

#[test]
fn test_levels_saved_tracking() {
    let mut engine = ChronoBacktrackEngine::new();

    let _decision = engine.decide_backtrack(100, 50, 3);

    // Should track levels saved
    if engine.stats().chrono_backtracks > 0 {
        assert!(engine.stats().levels_saved > 0);
    }
}

#[test]
fn test_locality_tracking() {
    let mut engine = ChronoBacktrackEngine::new();

    // Make several chronological decisions to build locality
    for _ in 0..5 {
        engine.record_decision(true);
    }

    assert!(engine.should_use_locality());

    engine.clear_history();
    assert!(!engine.should_use_locality());
}

#[test]
fn test_stats_reset() {
    let mut engine = ChronoBacktrackEngine::new();

    engine.stats.chrono_backtracks = 50;
    engine.stats.levels_saved = 200;

    engine.reset_stats();

    assert_eq!(engine.stats().chrono_backtracks, 0);
    assert_eq!(engine.stats().levels_saved, 0);
}
