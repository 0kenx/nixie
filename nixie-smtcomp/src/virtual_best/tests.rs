//! `tests`: tests for `virtual_best`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::time::Duration;

fn make_result(path: &str, status: BenchmarkStatus, time_ms: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(path),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_virtual_best_single_solver() {
    let results = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 100),
        make_result("/tmp/b.smt2", BenchmarkStatus::Unsat, 200),
    ];

    let mut vbs = VirtualBestSolver::new();
    vbs.add_solver("Solver A", results);

    let vbs_results = vbs.calculate();
    assert_eq!(vbs_results.len(), 2);

    let stats = vbs.calculate_stats();
    assert_eq!(stats.solved, 2);
}

#[test]
fn test_virtual_best_multiple_solvers() {
    let results_a = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 100),
        make_result("/tmp/b.smt2", BenchmarkStatus::Timeout, 60000),
    ];

    let results_b = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 200), // Slower
        make_result("/tmp/b.smt2", BenchmarkStatus::Sat, 500), // Solves it
    ];

    let mut vbs = VirtualBestSolver::new();
    vbs.add_solver("Solver A", results_a);
    vbs.add_solver("Solver B", results_b);

    let vbs_results = vbs.calculate();
    assert_eq!(vbs_results.len(), 2);

    // Benchmark a: A is faster
    let a = vbs_results
        .iter()
        .find(|r| r.path.ends_with("a.smt2"))
        .expect("test operation should succeed");
    assert_eq!(a.best_solver, "Solver A");
    assert_eq!(a.time, Duration::from_millis(100));

    // Benchmark b: B solves it
    let b = vbs_results
        .iter()
        .find(|r| r.path.ends_with("b.smt2"))
        .expect("test operation should succeed");
    assert_eq!(b.best_solver, "Solver B");
    assert!(b.is_solved());

    let stats = vbs.calculate_stats();
    assert_eq!(stats.solved, 2);
}

#[test]
fn test_unique_solves() {
    let results_a = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 100),
        make_result("/tmp/b.smt2", BenchmarkStatus::Timeout, 60000),
    ];

    let results_b = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Timeout, 60000),
        make_result("/tmp/b.smt2", BenchmarkStatus::Sat, 500),
    ];

    let mut vbs = VirtualBestSolver::new();
    vbs.add_solver("Solver A", results_a);
    vbs.add_solver("Solver B", results_b);

    let stats = vbs.calculate_stats();

    // Each solver uniquely solves one benchmark
    assert_eq!(stats.unique_solves.get("Solver A"), Some(&1));
    assert_eq!(stats.unique_solves.get("Solver B"), Some(&1));
}

#[test]
fn test_cactus_data() {
    let results = vec![
        make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 100),
        make_result("/tmp/b.smt2", BenchmarkStatus::Sat, 300),
        make_result("/tmp/c.smt2", BenchmarkStatus::Sat, 200),
    ];

    let mut vbs = VirtualBestSolver::new();
    vbs.add_solver("Solver A", results);

    let cactus = vbs.cactus_data();
    assert_eq!(cactus.len(), 3);
    assert_eq!(cactus[0].solved, 1);
    assert!(cactus[0].time < cactus[1].time);
}

#[test]
fn test_comparison_report() {
    let results_a = vec![make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 100)];
    let results_b = vec![make_result("/tmp/a.smt2", BenchmarkStatus::Sat, 200)];

    let mut vbs = VirtualBestSolver::new();
    vbs.add_solver("Solver A", results_a);
    vbs.add_solver("Solver B", results_b);

    let report = vbs.comparison_report();
    assert!(report.contains("Virtual Best Solver"));
    assert!(report.contains("Solver A"));
    assert!(report.contains("Solver B"));
}
