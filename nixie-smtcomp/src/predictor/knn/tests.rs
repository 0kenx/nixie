//! `tests`: tests for `knn`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::predictor::dataset::{Dataset, Sample};
use rand::SeedableRng;

fn make_sample(atom: f64, rt: f64) -> Sample {
    Sample {
        features: Features {
            atom_count: atom,
            ..Default::default()
        },
        runtime_seconds: rt,
        status: BenchmarkStatus::Sat,
    }
}

#[test]
fn test_knn_k1_nearest() {
    let mut ds = Dataset::new();
    ds.push(make_sample(0.0, 0.05)); // trivial
    ds.push(make_sample(50.0, 5.0)); // medium
    ds.push(make_sample(100.0, 30.0)); // hard

    let mut model = KnnRegressor::new(1);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);

    // Query exactly at atom=0 should be closest to first sample
    let query = Features {
        atom_count: 0.0,
        ..Default::default()
    };
    let rt = model.predict_runtime(&query);
    // Should be close to 0.05
    assert!(rt < 1.0, "Expected trivial runtime, got {rt}");
}

#[test]
fn test_knn_handles_zero_distance() {
    let mut ds = Dataset::new();
    ds.push(make_sample(42.0, 1.0));
    ds.push(make_sample(42.0, 1.0)); // duplicate

    let mut model = KnnRegressor::new(2);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);

    let query = Features {
        atom_count: 42.0,
        ..Default::default()
    };
    let rt = model.predict_runtime(&query);
    assert!(rt.is_finite(), "NaN/Inf when distance is zero: got {rt}");
}
