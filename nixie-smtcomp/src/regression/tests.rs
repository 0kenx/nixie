//! `tests`: tests for `regression`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;
use std::time::Duration;

fn make_result(name: &str, status: BenchmarkStatus, time_ms: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/{}", name)),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_no_regression() {
    let baseline = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Unsat, 200),
    ];

    let current = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 90),
        make_result("b.smt2", BenchmarkStatus::Unsat, 180),
    ];

    let detector = RegressionDetector::default();
    let analysis = detector.analyze(&baseline, &current);

    assert!(!analysis.has_regressions);
    assert!(analysis.passes());
}

#[test]
fn test_solve_count_regression() {
    let baseline = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Unsat, 200),
    ];

    let current = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Timeout, 60000),
    ];

    let detector = RegressionDetector::default();
    let analysis = detector.analyze(&baseline, &current);

    assert!(analysis.has_regressions);
    assert!(
        analysis
            .findings
            .iter()
            .any(|f| f.regression_type == RegressionType::NewTimeout)
    );
}

#[test]
fn test_soundness_regression() {
    let baseline = vec![make_result("a.smt2", BenchmarkStatus::Sat, 100)];

    let mut wrong_result = make_result("a.smt2", BenchmarkStatus::Unsat, 100);
    wrong_result.correct = Some(false);
    let current = vec![wrong_result];

    let detector = RegressionDetector::default();
    let analysis = detector.analyze(&baseline, &current);

    assert!(analysis.has_critical_regressions);
    assert!(!analysis.passes());
}

#[test]
fn test_time_regression() {
    let baseline = vec![make_result("a.smt2", BenchmarkStatus::Sat, 100)];
    let current = vec![make_result("a.smt2", BenchmarkStatus::Sat, 500)]; // 5x slower

    let config = RegressionConfig::default();
    let detector = RegressionDetector::new(config);
    let analysis = detector.analyze(&baseline, &current);

    assert!(
        analysis
            .findings
            .iter()
            .any(|f| f.regression_type == RegressionType::IndividualTimeRegression)
    );
}

#[test]
fn test_improvement_detection() {
    let baseline = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Timeout, 60000),
    ];

    let current = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Sat, 500), // Now solved
    ];

    let detector = RegressionDetector::default();
    let analysis = detector.analyze(&baseline, &current);

    assert!(!analysis.improvements.is_empty());
}

#[test]
fn test_report_generation() {
    let baseline = vec![make_result("a.smt2", BenchmarkStatus::Sat, 100)];
    let current = vec![make_result("a.smt2", BenchmarkStatus::Timeout, 60000)];

    let detector = RegressionDetector::default();
    let analysis = detector.analyze(&baseline, &current);

    let report = analysis.report();
    assert!(report.contains("Regression Analysis"));
    assert!(report.contains("FAIL") || report.contains("regressions"));
}
