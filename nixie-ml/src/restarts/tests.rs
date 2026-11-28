//! `tests`: tests for `restarts`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_restart_decision() {
    let decision = RestartDecision::new(true, 0.8, 100.0);
    assert!(decision.should_restart);
    assert!(decision.is_confident(0.7));
}
