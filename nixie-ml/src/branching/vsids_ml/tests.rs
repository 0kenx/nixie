//! `tests`: tests for `vsids_ml`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_ml_vsids_creation() {
    let vsids = MLEnhancedVSIDS::default_config();
    assert_eq!(vsids.stats.predictions, 0);
}

#[test]
fn test_ml_vsids_bump_activity() {
    let mut vsids = MLEnhancedVSIDS::default_config();

    vsids.bump_activity(0);
    vsids.bump_activity(0);
    vsids.bump_activity(1);

    assert!(vsids.get_activity(0) > vsids.get_activity(1));
}

#[test]
fn test_ml_vsids_select_variable() {
    let mut vsids = MLEnhancedVSIDS::default_config();

    vsids.bump_activity(1);
    vsids.bump_activity(1);

    let decision = vsids.select_variable(&[0, 1, 2]);
    assert!(decision.is_some());
    assert_eq!(decision.expect("test operation should succeed").variable, 1);
}

#[test]
fn test_ml_vsids_decay() {
    let mut vsids = MLEnhancedVSIDS::default_config();

    vsids.bump_activity(0);
    let initial_inc = vsids.activity_inc;

    vsids.decay_activities();
    // In VSIDS, activity_inc is divided by decay_factor (< 1),
    // so it INCREASES after decay to give more weight to recent events
    assert!(vsids.activity_inc > initial_inc);
}

#[test]
fn test_ml_vsids_rescale() {
    let mut vsids = MLEnhancedVSIDS::default_config();

    *vsids.activities.entry(0).or_insert(0.0) = 1e101;
    vsids.bump_activity(0);

    // Should have rescaled
    assert!(vsids.get_activity(0) < 1e100);
}
