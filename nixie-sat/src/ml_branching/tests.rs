//! `tests`: tests for `ml_branching`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_ml_branching_creation() {
    let ml = MLBranching::default();
    assert_eq!(ml.stats().predictions, 0);
    assert_eq!(ml.num_learned_vars(), 0);
}

#[test]
fn test_predict_branch() {
    let mut ml = MLBranching::default();
    let candidates = vec![Var(0), Var(1), Var(2)];

    let result = ml.predict_branch(&candidates);
    assert!(result.is_some());

    let (var, _polarity, confidence) =
        result.expect("Prediction must succeed with valid candidates");
    assert!(candidates.contains(&var));
    assert!((0.0..=1.0).contains(&confidence));
    assert_eq!(ml.stats().predictions, 1);
}

#[test]
fn test_empty_candidates() {
    let mut ml = MLBranching::default();
    let candidates = vec![];

    let result = ml.predict_branch(&candidates);
    assert!(result.is_none());
}

#[test]
fn test_learn_from_conflict() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);
    let v1 = Var(1);

    let conflict = vec![Lit::pos(v0), Lit::neg(v1)];
    ml.learn_from_conflict(&conflict, v0, true);

    assert_eq!(ml.stats().learning_updates, 1);
    assert_eq!(ml.stats().correct_predictions, 1);
    assert!(ml.num_learned_vars() > 0);
}

#[test]
fn test_update_propagation() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);

    ml.update_propagation(v0, true);
    ml.update_propagation(v0, true);
    ml.update_propagation(v0, false);

    assert!(ml.features.contains_key(&v0));
}

#[test]
fn test_update_depth_preference() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);

    ml.update_depth_preference(v0, 5, 10);

    assert!(ml.features.contains_key(&v0));
    let features = ml.features.get(&v0).expect("Features must exist for v0");
    assert!(features.depth_preference > 0.0);
}

#[test]
fn test_predict_restart() {
    let mut ml = MLBranching::default();

    // Add some conflict history
    for i in 0..10 {
        let conflict = vec![Lit::pos(Var(i)), Lit::neg(Var(i + 1))];
        ml.conflict_history.push(conflict);
    }

    let _should_restart = ml.predict_restart(100, 3.0);
    assert!(ml.stats().restart_predictions <= 1);
}

#[test]
fn test_decay_features() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);

    // Set initial activity to a non-zero value
    ml.features.entry(v0).or_default().activity = 1.0;
    ml.features.entry(v0).or_default().conflict_rate = 0.8;

    let initial_activity = ml
        .features
        .get(&v0)
        .expect("Features must exist for v0")
        .activity;
    let initial_conflict = ml
        .features
        .get(&v0)
        .expect("Features must exist for v0")
        .conflict_rate;

    ml.decay_features();

    let decayed_activity = ml
        .features
        .get(&v0)
        .expect("Features must exist for v0 after decay")
        .activity;
    let decayed_conflict = ml
        .features
        .get(&v0)
        .expect("Features must exist for v0 after decay")
        .conflict_rate;

    assert!(decayed_activity < initial_activity);
    assert!(decayed_conflict < initial_conflict);
}

#[test]
fn test_clause_similarity() {
    let ml = MLBranching::default();
    let v0 = Var(0);
    let v1 = Var(1);
    let v2 = Var(2);

    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let clause2 = vec![Lit::pos(v0), Lit::pos(v2)];

    let similarity = ml.clause_similarity(&clause1, &clause2);
    assert!(similarity > 0.0 && similarity < 1.0);
}

#[test]
fn test_identical_clauses_similarity() {
    let ml = MLBranching::default();
    let v0 = Var(0);
    let v1 = Var(1);

    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let clause2 = vec![Lit::pos(v0), Lit::pos(v1)];

    let similarity = ml.clause_similarity(&clause1, &clause2);
    assert_eq!(similarity, 1.0);
}

#[test]
fn test_stats_accuracy() {
    let mut stats = MLBranchingStats::default();
    assert_eq!(stats.accuracy(), 0.0);

    stats.predictions = 10;
    stats.correct_predictions = 7;
    stats.incorrect_predictions = 3;

    assert_eq!(stats.accuracy(), 0.7);
}

#[test]
fn test_clear() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);

    ml.update_propagation(v0, true);
    ml.stats.predictions = 10;

    ml.clear();

    assert_eq!(ml.num_learned_vars(), 0);
    assert_eq!(ml.stats().predictions, 0);
}

#[test]
fn test_export_features() {
    let mut ml = MLBranching::default();
    let v0 = Var(0);
    let v1 = Var(1);

    ml.update_propagation(v0, true);
    ml.update_propagation(v1, true);

    let exported = ml.export_features();
    assert_eq!(exported.len(), 2);
}

#[test]
fn test_config_default() {
    let config = MLBranchingConfig::default();
    assert!(config.learning_rate > 0.0);
    assert!(config.discount_factor > 0.0 && config.discount_factor < 1.0);
    assert!(config.exploration_rate >= 0.0 && config.exploration_rate <= 1.0);
}

#[test]
fn test_stats_display() {
    let stats = MLBranchingStats {
        predictions: 100,
        correct_predictions: 75,
        incorrect_predictions: 25,
        learning_updates: 150,
        avg_confidence: 0.85,
        restart_predictions: 10,
    };

    let display = stats.display();
    assert!(display.contains("100"));
    assert!(display.contains("75.00%"));
}
