//! `tests`: tests for `benchmark`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_benchmark_harness_creation() {
    let harness = BenchmarkHarness::new();
    assert_eq!(harness.results().len(), 0);
    assert_eq!(harness.num_sat(), 0);
    assert_eq!(harness.num_unsat(), 0);
}

#[test]
fn test_benchmark_with_timeout() {
    let harness = BenchmarkHarness::new().with_timeout(10);
    assert_eq!(harness.timeout, Some(10));
}

#[test]
fn test_summary_report_empty() {
    let harness = BenchmarkHarness::new();
    let report = harness.summary_report();
    assert!(report.contains("BENCHMARK SUMMARY"));
    assert!(report.contains("Total Instances:    0"));
}

#[test]
fn test_detailed_report_empty() {
    let harness = BenchmarkHarness::new();
    let report = harness.detailed_report();
    assert!(report.contains("BENCHMARK SUMMARY"));
}

#[test]
fn test_clear_results() {
    let mut harness = BenchmarkHarness::new();
    harness.clear();
    assert_eq!(harness.results().len(), 0);
}

#[test]
fn test_stats_aggregator_creation() {
    let harness = BenchmarkHarness::new();
    let aggregator = harness.to_stats_aggregator();
    assert_eq!(aggregator.num_runs(), 0);
}

#[test]
fn test_time_calculations() {
    let harness = BenchmarkHarness::new();
    assert_eq!(harness.total_time(), Duration::ZERO);
    assert_eq!(harness.average_time(), Duration::ZERO);
}
