//! `tests`: tests for `predictor`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_default_model_is_fitted() {
    let model = default_model();
    assert!(model.is_fitted);
}

#[test]
fn test_default_model_predicts_finite() {
    let model = default_model();
    let f = Features::default();
    let rt = model.predict_runtime(&f);
    assert!(rt.is_finite());
    assert!(rt >= 0.0);
}

#[test]
fn test_synthetic_seed_dataset_size() {
    let ds = synthetic_seed_dataset();
    assert!(ds.len() >= 20, "Seed dataset too small: {}", ds.len());
}

#[test]
fn test_train_model_from_real_dataset() {
    let seed = synthetic_seed_dataset();
    let model = train_model(&seed);
    assert!(model.is_fitted);
    let f = Features::default();
    assert!(model.predict_runtime(&f).is_finite());
}
