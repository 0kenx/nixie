//! `tests`: tests for `engine`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_engine_recommends_for_real_formula() {
    let mut engine = MlTacticEngine::new();
    let rec = engine.recommend("(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n");
    assert!(rec.tactic_id < NUM_DEFAULT_TACTICS);
    assert!(!rec.tactic_name.is_empty());
    assert!(rec.confidence >= 0.0 && rec.confidence <= 1.0);
}

#[test]
fn test_engine_records_outcome_and_learns() {
    let mut engine = MlTacticEngine::new();
    let formula = "(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";
    for _ in 0..8 {
        let _ = engine.recommend(formula);
        engine.record_outcome(true, 0.5, 3);
    }
    engine.retrain_now();
    assert!(
        engine.training_samples() >= 8,
        "engine should have accumulated feedback samples"
    );
}

#[test]
fn test_engine_record_without_recommend_is_noop() {
    let mut engine = MlTacticEngine::new();
    // No recommend() called yet: recording must not panic or learn.
    engine.record_outcome(true, 1.0, 0);
    assert_eq!(engine.training_samples(), 0);
}

#[test]
fn test_tactic_name_stable() {
    assert_eq!(tactic_name(0), "simplify-preprocess");
    assert_eq!(tactic_name(4), "portfolio");
    assert_eq!(tactic_name(99), "default");
}
