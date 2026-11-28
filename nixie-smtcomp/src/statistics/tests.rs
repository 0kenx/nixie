//! `tests`: tests for `statistics`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;

fn make_result(status: BenchmarkStatus, time_ms: u64) -> SingleResult {
    make_result_with_id(status, time_ms, time_ms)
}

fn make_result_with_id(status: BenchmarkStatus, time_ms: u64, id: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/test_{}.smt2", id)),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_statistics_from_durations() {
    let durations = vec![
        Duration::from_millis(100),
        Duration::from_millis(200),
        Duration::from_millis(300),
        Duration::from_millis(400),
        Duration::from_millis(500),
    ];

    let stats = Statistics::from_durations(&durations);

    assert_eq!(stats.count, 5);
    assert_eq!(stats.min_time, Duration::from_millis(100));
    assert_eq!(stats.max_time, Duration::from_millis(500));
    assert_eq!(stats.median_time, Duration::from_millis(300));
}

#[test]
fn test_solver_comparison() {
    // Use same benchmark IDs (1, 2, 3) for both result sets
    let results_a = vec![
        make_result_with_id(BenchmarkStatus::Sat, 100, 1), // bench 1: solved by A
        make_result_with_id(BenchmarkStatus::Unsat, 200, 2), // bench 2: solved by A
        make_result_with_id(BenchmarkStatus::Timeout, 1000, 3), // bench 3: not solved by A
    ];

    let results_b = vec![
        make_result_with_id(BenchmarkStatus::Sat, 150, 1), // bench 1: solved by B
        make_result_with_id(BenchmarkStatus::Timeout, 1000, 2), // bench 2: not solved by B
        make_result_with_id(BenchmarkStatus::Sat, 300, 3), // bench 3: solved by B
    ];

    let comparison = SolverComparison::compare("A", &results_a, "B", &results_b);

    // Bench 1: both solved, A faster (100ms vs 150ms)
    // Bench 2: only A solved
    // Bench 3: only B solved
    assert_eq!(comparison.both_solved, 1);
    assert_eq!(comparison.only_a_solved, 1);
    assert_eq!(comparison.only_b_solved, 1);
}

#[test]
fn test_cactus_data() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, 100),
        make_result(BenchmarkStatus::Sat, 300),
        make_result(BenchmarkStatus::Sat, 200),
        make_result(BenchmarkStatus::Timeout, 1000),
    ];

    let cactus = cactus_data(&results);

    assert_eq!(cactus.len(), 3); // Only solved benchmarks
    assert_eq!(cactus[0].solved, 1);
    assert!(cactus[0].time < cactus[1].time); // Should be sorted
}

#[test]
fn test_difficulty_analysis() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, 100),       // Easy
        make_result(BenchmarkStatus::Sat, 5000),      // Medium
        make_result(BenchmarkStatus::Sat, 30000),     // Hard
        make_result(BenchmarkStatus::Timeout, 70000), // Very hard
    ];

    let analysis = DifficultyAnalysis::from_results(&results);

    assert_eq!(analysis.easy.total, 1);
    assert_eq!(analysis.medium.total, 1);
    assert_eq!(analysis.hard.total, 1);
    assert_eq!(analysis.very_hard.total, 1);
}
