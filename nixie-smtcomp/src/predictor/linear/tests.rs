//! `tests`: tests for `linear`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::predictor::dataset::Sample;
use rand::SeedableRng;

fn make_dataset_linear(n: usize) -> Dataset {
    // runtime = exp(0.5 * atom_count / 100) - 1  (roughly linear in log-space)
    let mut ds = Dataset::new();
    for i in 0..n {
        let f = Features {
            atom_count: i as f64,
            ..Default::default()
        };
        let rt = (0.5 * i as f64 / 100.0_f64).exp() - 1.0;
        ds.push(Sample {
            features: f,
            runtime_seconds: rt.max(0.001),
            status: crate::benchmark::BenchmarkStatus::Sat,
        });
    }
    ds
}

#[test]
fn test_linear_fits_and_predicts() {
    let ds = make_dataset_linear(50);
    let mut model = LinearRegressor::new(1e-3);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    let report = model.fit(&ds, &config, &mut rng);
    assert!(model.is_fitted);
    assert!(report.epochs > 0);
    assert!(report.mae_seconds >= 0.0);
}

#[test]
fn test_linear_json_round_trip() {
    let ds = make_dataset_linear(20);
    let mut model = LinearRegressor::new(1e-3);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(1);
    model.fit(&ds, &config, &mut rng);

    let json = model.to_json();
    let restored = LinearRegressor::from_json(&json).expect("json parse failed");
    let f = Features::default();
    let p1 = model.predict_runtime(&f);
    let p2 = restored.predict_runtime(&f);
    assert!((p1 - p2).abs() < 1e-9);
}
