//! `tests`: tests for `selector`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_selector_creation() {
    let selector = TacticSelector::default_config();
    assert_eq!(selector.stats.predictions, 0);
}

#[test]
fn test_tactic_selector_select() {
    let mut selector = TacticSelector::default_config();
    let features = FormulaFeatures::default();

    let selection = selector.select_tactic(&features);
    assert!(selection.tactic_id < selector.config.num_tactics);
}

#[test]
fn test_tactic_selector_learn() {
    let mut selector = TacticSelector::default_config();
    let features = FormulaFeatures::default();

    let feedback = TacticFeedback {
        was_successful: true,
        actual_time: 5.0,
        conflicts: 1000,
    };

    selector.learn_from_feedback(&features, 0, feedback);
    assert_eq!(selector.stats.correct, 1);
}

/// End-to-end learning: after consistent feedback that tactic 1 works for
/// one family of formulas and tactic 4 for another, the trained selector
/// must actually predict those tactics for the respective feature
/// vectors – proving `learn_from_feedback` really trains the model.
#[test]
fn test_selector_learns_to_pick_successful_tactic() {
    let mut selector = TacticSelector::default_config();

    // Two clearly distinguishable feature vectors (differ in slot 0).
    let mut a = vec![0.0; TACTIC_FEATURE_SIZE];
    a[0] = 0.1;
    let feature_a = FormulaFeatures::from_vec(a);

    let mut b = vec![0.0; TACTIC_FEATURE_SIZE];
    b[0] = 0.9;
    let feature_b = FormulaFeatures::from_vec(b);

    let ok = |t: f64| TacticFeedback {
        was_successful: true,
        actual_time: t,
        conflicts: 10,
    };

    for _ in 0..6 {
        selector.learn_from_feedback(&feature_a, 1, ok(1.0));
        selector.learn_from_feedback(&feature_b, 4, ok(2.0));
    }
    selector.retrain_now();

    assert_eq!(selector.training_samples(), 12);
    assert_eq!(selector.stats.correct, 12);

    let pick_a = selector.select_tactic(&feature_a);
    let pick_b = selector.select_tactic(&feature_b);
    assert_eq!(
        pick_a.tactic_id, 1,
        "selector should learn tactic 1 for feature family A"
    );
    assert_eq!(
        pick_b.tactic_id, 4,
        "selector should learn tactic 4 for feature family B"
    );
}

/// A model round-trips through save/load with its learned structure
/// intact, so persistence across runs is meaningful.
#[test]
fn test_selector_model_persists_learning() {
    let mut selector = TacticSelector::default_config();
    let mut a = vec![0.0; TACTIC_FEATURE_SIZE];
    a[0] = 0.2;
    let feature_a = FormulaFeatures::from_vec(a);
    for _ in 0..8 {
        selector.learn_from_feedback(
            &feature_a,
            3,
            TacticFeedback {
                was_successful: true,
                actual_time: 1.0,
                conflicts: 1,
            },
        );
    }
    selector.retrain_now();
    let saved = selector.save_model().expect("save should succeed");

    let mut restored = TacticSelector::default_config();
    restored.load_model(&saved).expect("load should succeed");
    assert_eq!(
        restored.select_tactic(&feature_a).tactic_id,
        selector.select_tactic(&feature_a).tactic_id
    );
}
