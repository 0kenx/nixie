//! `tests`: tests for `benchmark`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_benchmark_status_as_str() {
    assert_eq!(BenchmarkStatus::Sat.as_str(), "sat");
    assert_eq!(BenchmarkStatus::Unsat.as_str(), "unsat");
    assert_eq!(BenchmarkStatus::Timeout.as_str(), "timeout");
}

#[test]
fn test_benchmark_status_matches_expected() {
    assert_eq!(
        BenchmarkStatus::Sat.matches_expected(&ExpectedStatus::Sat),
        Some(true)
    );
    assert_eq!(
        BenchmarkStatus::Sat.matches_expected(&ExpectedStatus::Unsat),
        Some(false)
    );
    assert_eq!(
        BenchmarkStatus::Timeout.matches_expected(&ExpectedStatus::Sat),
        None
    );
}

#[test]
fn test_run_summary_from_results() {
    let meta = BenchmarkMeta {
        path: PathBuf::from("/tmp/test.smt2"),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };

    let results = vec![
        SingleResult::new(&meta, BenchmarkStatus::Sat, Duration::from_millis(100)),
        SingleResult::new(&meta, BenchmarkStatus::Unsat, Duration::from_millis(200)),
        SingleResult::new(&meta, BenchmarkStatus::Timeout, Duration::from_millis(1000)),
    ];

    let summary = RunSummary::from_results(&results);
    assert_eq!(summary.total, 3);
    assert_eq!(summary.sat, 1);
    assert_eq!(summary.unsat, 1);
    assert_eq!(summary.timeouts, 1);
    assert_eq!(summary.solved(), 2);
}

#[test]
fn test_runner_config_builder() {
    let config = RunnerConfig::new(Duration::from_secs(30))
        .with_memory_limit(1024 * 1024)
        .with_default_logic("QF_LIA")
        .with_continue_on_error(false)
        .with_num_workers(4);

    assert_eq!(config.timeout, Duration::from_secs(30));
    assert_eq!(config.memory_limit, 1024 * 1024);
    assert_eq!(config.default_logic, Some("QF_LIA".to_string()));
    assert!(!config.continue_on_error);
    assert_eq!(config.num_workers, 4);
}
