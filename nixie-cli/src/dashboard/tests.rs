//! `tests`: tests for `dashboard`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use std::sync::atomic::Ordering;

use super::*;

#[test]
fn test_dashboard_state_creation() {
    let state = DashboardState::new();
    assert!(!state.is_paused());
}

#[test]
fn test_dashboard_pause_resume() {
    let state = DashboardState::new();

    state.paused.store(true, Ordering::Relaxed);
    assert!(state.is_paused());

    state.paused.store(false, Ordering::Relaxed);
    assert!(!state.is_paused());
}
