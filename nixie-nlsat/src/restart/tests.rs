//! `tests`: tests for `restart`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_luby_sequence() {
    // First 15 elements: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8
    let expected = [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8];
    for (i, &exp) in expected.iter().enumerate() {
        assert_eq!(luby_sequence(i as u64), exp, "Luby[{}] failed", i);
    }
}

#[test]
fn test_fixed_restart() {
    let mut manager = RestartManager::new(RestartStrategy::Fixed { interval: 100 });

    for i in 0..100 {
        manager.record_conflict();
        if i < 99 {
            assert!(!manager.should_restart(None));
        } else {
            assert!(manager.should_restart(None));
        }
    }

    manager.restart();
    assert_eq!(manager.num_restarts(), 1);
    assert_eq!(manager.conflicts_since_restart, 0);
}

#[test]
fn test_geometric_restart() {
    let mut manager = RestartManager::new(RestartStrategy::Geometric {
        initial: 100,
        multiplier: 1.5,
    });

    assert_eq!(manager.current_limit(), 100);

    for _ in 0..100 {
        manager.record_conflict();
    }
    assert!(manager.should_restart(None));

    manager.restart();
    assert_eq!(manager.current_limit(), 150); // 100 * 1.5
}

#[test]
fn test_luby_restart() {
    let mut manager = RestartManager::new(RestartStrategy::Luby { unit: 10 });

    // First restart at 1*10 = 10
    assert_eq!(manager.current_limit(), 10);

    for _ in 0..10 {
        manager.record_conflict();
    }
    assert!(manager.should_restart(None));

    manager.restart();
    // Second restart at 1*10 = 10
    assert_eq!(manager.current_limit(), 10);

    for _ in 0..10 {
        manager.record_conflict();
    }
    assert!(manager.should_restart(None));

    manager.restart();
    // Third restart at 2*10 = 20
    assert_eq!(manager.current_limit(), 20);
}

#[test]
fn test_glucose_restart() {
    let mut manager = RestartManager::new(RestartStrategy::Glucose {
        window_size: 5,
        threshold_factor: 1.25,
    });

    // Fill history with LBD values
    for lbd in [2.0, 2.5, 3.0, 2.5, 2.0] {
        assert!(!manager.should_restart(Some(lbd)));
    }

    // Average is 2.4, threshold is 2.4 * 1.25 = 3.0
    // LBD > 3.0 should trigger restart
    assert!(manager.should_restart(Some(3.5)));
    assert!(!manager.should_restart(Some(2.0)));
}

#[test]
fn test_restart_manager_default() {
    let manager = RestartManager::new(RestartStrategy::default());
    // Default is Luby with unit 512
    assert_eq!(manager.current_limit(), 512); // luby(0) = 1
}
