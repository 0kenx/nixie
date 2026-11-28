//! `tests`: tests for `cicd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_cicd_report_creation() {
    let report = CicdReport::new();
    assert_eq!(report.version, "1.0");
    assert_eq!(report.status, CicdStatus::Success);
    assert_eq!(report.summary.total, 0);
}

#[test]
fn test_add_result_success() {
    let mut report = CicdReport::new();
    report.add_result("test.smt2".to_string(), "sat".to_string(), 100, None);

    assert_eq!(report.summary.total, 1);
    assert_eq!(report.summary.sat, 1);
    assert_eq!(report.summary.total_time_ms, 100);
    assert_eq!(report.status, CicdStatus::Success);
}

#[test]
fn test_add_result_error() {
    let mut report = CicdReport::new();
    report.add_result(
        "test.smt2".to_string(),
        "error".to_string(),
        100,
        Some("Parse error".to_string()),
    );

    assert_eq!(report.summary.total, 1);
    assert_eq!(report.summary.errors, 1);
    assert_eq!(report.status, CicdStatus::Error);
}

#[test]
fn test_finalize() {
    let mut report = CicdReport::new();
    report.add_result("test1.smt2".to_string(), "sat".to_string(), 100, None);
    report.add_result("test2.smt2".to_string(), "unsat".to_string(), 200, None);
    report.finalize();

    assert_eq!(report.summary.avg_time_ms, 150.0);
}

#[test]
fn test_exit_code() {
    let mut report = CicdReport::new();
    assert_eq!(report.exit_code(), 0);

    report.status = CicdStatus::Failure;
    assert_eq!(report.exit_code(), 1);

    report.status = CicdStatus::Error;
    assert_eq!(report.exit_code(), 2);
}

#[test]
fn test_format_annotation_github() {
    let platform = Some("GitHub Actions".to_string());
    let annotation = format_annotation(&platform, "error", "test.smt2", "Parse error");
    assert!(annotation.starts_with("::error"));
    assert!(annotation.contains("test.smt2"));
}
