//! `tests`: tests for `dataset`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use rand::SeedableRng;

fn make_sample(rt: f64) -> Sample {
    Sample {
        features: Features::default(),
        runtime_seconds: rt,
        status: BenchmarkStatus::Sat,
    }
}

#[test]
fn test_dataset_push_len() {
    let mut ds = Dataset::new();
    assert!(ds.is_empty());
    ds.push(make_sample(1.0));
    ds.push(make_sample(2.0));
    assert_eq!(ds.len(), 2);
}

#[test]
fn test_shuffle_split_sizes() {
    let mut ds = Dataset::new();
    for i in 0..10 {
        ds.push(make_sample(i as f64));
    }
    let mut rng = rand::rngs::StdRng::seed_from_u64(42);
    let (train, test) = ds.shuffle_split(0.8, &mut rng);
    assert_eq!(train.len() + test.len(), 10);
    assert_eq!(train.len(), 8);
}

#[test]
fn test_k_fold_counts() {
    let mut ds = Dataset::new();
    for i in 0..10 {
        ds.push(make_sample(i as f64));
    }
    let folds = ds.k_fold(5);
    assert_eq!(folds.len(), 5);
    for (train, val) in &folds {
        assert_eq!(train.len() + val.len(), 10);
        assert_eq!(val.len(), 2);
    }
}

#[test]
fn test_k_fold_zero_returns_empty() {
    let mut ds = Dataset::new();
    ds.push(make_sample(1.0));
    assert!(ds.k_fold(0).is_empty());
}
