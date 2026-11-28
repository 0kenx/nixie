//! `tests`: tests for `html_report`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;
use std::time::Duration;

fn make_result(status: BenchmarkStatus, time_ms: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/test_{}.smt2", time_ms)),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_html_report_config() {
    let config = HtmlReportConfig::new("Test Report")
        .with_solver("TestSolver", "1.0.0")
        .with_details(false);

    assert_eq!(config.title, "Test Report");
    assert_eq!(config.solver_name, "TestSolver");
    assert!(!config.include_details);
}

#[test]
fn test_html_report_generation() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, 100),
        make_result(BenchmarkStatus::Unsat, 200),
        make_result(BenchmarkStatus::Timeout, 60000),
    ];

    let config = HtmlReportConfig::new("Test Report");
    let generator = HtmlReportGenerator::new(config);
    let html = generator
        .generate(&results)
        .expect("test operation should succeed");

    assert!(html.contains("<!DOCTYPE html>"));
    assert!(html.contains("Test Report"));
    assert!(html.contains("Total Benchmarks"));
}

#[test]
fn test_comparison_report() {
    let mut solver_results = HashMap::new();
    solver_results.insert(
        "Solver A".to_string(),
        vec![
            make_result(BenchmarkStatus::Sat, 100),
            make_result(BenchmarkStatus::Sat, 200),
        ],
    );
    solver_results.insert(
        "Solver B".to_string(),
        vec![
            make_result(BenchmarkStatus::Sat, 150),
            make_result(BenchmarkStatus::Timeout, 60000),
        ],
    );

    let html = generate_comparison_report(&solver_results, "Solver Comparison")
        .expect("test operation should succeed");
    assert!(html.contains("Solver A"));
    assert!(html.contains("Solver B"));
}
