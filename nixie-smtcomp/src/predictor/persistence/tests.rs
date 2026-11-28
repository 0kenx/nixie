//! `tests`: tests for `persistence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::predictor::dataset::{Dataset, Sample};
use crate::predictor::features::Features;
use crate::predictor::report::TrainingConfig;
use rand::SeedableRng;
use std::env;

fn make_tiny_dataset() -> Dataset {
    let mut ds = Dataset::new();
    for i in 0..5 {
        ds.push(Sample {
            features: Features {
                atom_count: i as f64 * 10.0,
                ..Default::default()
            },
            runtime_seconds: 0.1 * (i + 1) as f64,
            status: BenchmarkStatus::Sat,
        });
    }
    ds
}

#[test]
fn test_round_trip_linear() {
    let ds = make_tiny_dataset();
    let mut model = LinearRegressor::new(1e-3);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);

    let mut path = env::temp_dir();
    path.push("nixie_test_linear.json");
    save_to_file(&model, &path).expect("save failed");

    let loaded = load_from_file(&path).expect("load failed");
    let f = Features::default();
    let p1 = model.predict_runtime(&f);
    let p2 = loaded.predict_runtime(&f);
    assert!((p1 - p2).abs() < 1e-9);
}

#[test]
fn test_round_trip_knn() {
    use crate::predictor::knn::KnnRegressor;
    let ds = make_tiny_dataset();
    let mut model = KnnRegressor::new(2);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);

    let mut path = env::temp_dir();
    path.push("nixie_test_knn.json");
    save_to_file(&model, &path).expect("save failed");

    let loaded = load_from_file(&path).expect("load failed");
    let f = Features::default();
    let p1 = model.predict_runtime(&f);
    let p2 = loaded.predict_runtime(&f);
    assert!((p1 - p2).abs() < 1e-9);
}

#[test]
fn test_round_trip_tree() {
    use crate::predictor::tree::RegressionTree;
    let ds = make_tiny_dataset();
    let mut model = RegressionTree::new(4, 2);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);

    let mut path = env::temp_dir();
    path.push("nixie_test_tree.json");
    save_to_file(&model, &path).expect("save failed");

    let loaded = load_from_file(&path).expect("load failed");
    let f = Features::default();
    let p1 = model.predict_runtime(&f);
    let p2 = loaded.predict_runtime(&f);
    assert!((p1 - p2).abs() < 1e-9);
}

#[test]
fn test_rejects_unknown_kind() {
    let envelope = Envelope {
        nixie_predictor_version: CURRENT_VERSION.to_string(),
        kind: "nonexistent_model".to_string(),
        payload: serde_json::Value::Object(Default::default()),
    };
    let json = serde_json::to_string_pretty(&envelope).expect("serialize");
    let mut path = env::temp_dir();
    path.push("nixie_test_unknown_kind.json");
    std::fs::write(&path, &json).expect("write");
    let result = load_from_file(&path);
    let err = result.err().expect("should fail for unknown kind");
    assert!(err.to_string().contains("unknown predictor kind"));
}

#[test]
fn test_rejects_version_mismatch() {
    let envelope = Envelope {
        nixie_predictor_version: "0.0.0".to_string(),
        kind: "linear".to_string(),
        payload: serde_json::Value::Object(Default::default()),
    };
    let json = serde_json::to_string_pretty(&envelope).expect("serialize");
    let mut path = env::temp_dir();
    path.push("nixie_test_version_mismatch.json");
    std::fs::write(&path, &json).expect("write");
    let result = load_from_file(&path);
    let err = result.err().expect("should fail for version mismatch");
    assert!(err.to_string().contains("version mismatch"));
}
