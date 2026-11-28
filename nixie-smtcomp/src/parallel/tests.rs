//! `tests`: tests for `parallel`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::ExpectedStatus;
use std::path::PathBuf;

fn make_test_benchmark(content: &str) -> Benchmark {
    Benchmark {
        meta: BenchmarkMeta {
            path: PathBuf::from("/tmp/test.smt2"),
            logic: Some("QF_LIA".to_string()),
            expected_status: Some(ExpectedStatus::Sat),
            file_size: content.len() as u64,
            category: None,
            structural_features: None,
        },
        content: content.to_string(),
    }
}

#[test]
fn test_parallel_config_builder() {
    let config = ParallelConfig::new(Duration::from_secs(30))
        .with_num_threads(4)
        .with_memory_limit(1024 * 1024)
        .with_default_logic("QF_LIA");

    assert_eq!(config.timeout, Duration::from_secs(30));
    assert_eq!(config.num_threads, 4);
    assert_eq!(config.memory_limit, 1024 * 1024);
    assert_eq!(config.default_logic, Some("QF_LIA".to_string()));
}

#[test]
fn test_parallel_runner_single_benchmark() {
    let benchmark = make_test_benchmark(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)",
    );

    let runner = ParallelRunner::with_timeout(Duration::from_secs(10));
    let results = runner.run_all(&[benchmark]);

    assert_eq!(results.len(), 1);
    assert!(matches!(
        results[0].status,
        BenchmarkStatus::Sat | BenchmarkStatus::Unknown
    ));
}

#[test]
fn test_parallel_runner_multiple_benchmarks() {
    let benchmarks: Vec<_> = (0..5)
        .map(|i| {
            make_test_benchmark(&format!(
                "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x {}))\n(check-sat)",
                i
            ))
        })
        .collect();

    let runner =
        ParallelRunner::new(ParallelConfig::new(Duration::from_secs(10)).with_num_threads(2));
    let results = runner.run_all(&benchmarks);

    assert_eq!(results.len(), 5);
}

#[test]
fn test_parallel_progress() {
    let benchmarks: Vec<_> = (0..10)
        .map(|i| {
            make_test_benchmark(&format!(
                "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x {}))\n(check-sat)",
                i
            ))
        })
        .collect();

    let progress_count = Arc::new(AtomicUsize::new(0));
    let progress_count_clone = progress_count.clone();

    let callback: ProgressCallback = Box::new(move |_progress| {
        progress_count_clone.fetch_add(1, Ordering::Relaxed);
    });

    let _runner =
        ParallelRunner::new(ParallelConfig::new(Duration::from_secs(10)).with_num_threads(2));
    let config = ParallelConfig {
        progress_interval: 2,
        ..ParallelConfig::new(Duration::from_secs(10))
    };
    let runner = ParallelRunner::new(config);
    let _results = runner.run_all_with_progress(&benchmarks, Some(callback));

    // Progress should have been called at least once
    assert!(progress_count.load(Ordering::Relaxed) > 0);
}
