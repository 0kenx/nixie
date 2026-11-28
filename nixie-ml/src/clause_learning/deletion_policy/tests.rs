//! `tests`: tests for `deletion_policy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_deletion_decision() {
    let decision = DeletionDecision::new(1, true, 0.3);
    assert_eq!(decision.clause_id, 1);
    assert!(decision.should_delete);
}

#[test]
fn test_deletion_policy_creation() {
    let policy = DeletionPolicy::default_config();
    assert!(policy.predictor.is_some());
}

#[test]
fn test_deletion_policy_select_clauses() {
    let mut policy = DeletionPolicy::default_config();

    // Create some test clauses
    let clauses: Vec<(ClauseId, ClauseFeatures)> = (0..100)
        .map(|i| {
            let features = ClauseFeatures::extract(
                (i % 10) + 1, // varying LBD
                10,
                0.5,
                i,
                5,
                2,
                20,
                15,
            );
            (i, features)
        })
        .collect();

    // Target size is 10000, so with 100 clauses, should delete none
    let to_delete = policy.select_clauses_to_delete(&clauses);
    assert!(to_delete.is_empty());
}

#[test]
fn test_deletion_policy_should_delete() {
    let mut policy = DeletionPolicy::default_config();

    // Low quality clause (high LBD, low activity)
    let features = ClauseFeatures::extract(15, 50, 0.1, 1000, 0, 10, 50, 40);

    // Prediction may vary, but should be callable
    let _should_delete = policy.should_delete(&features);
}

#[test]
fn test_deletion_policy_glue_clauses() {
    let config = DeletionConfig {
        keep_glue: true,
        ..Default::default()
    };

    let mut policy = DeletionPolicy::new(config, None);

    // Glue clause (LBD = 2)
    let features = ClauseFeatures::extract(2, 5, 0.8, 10, 5, 2, 10, 5);

    let should_delete = policy.should_delete(&features);
    assert!(!should_delete); // Should not delete glue clauses
}
