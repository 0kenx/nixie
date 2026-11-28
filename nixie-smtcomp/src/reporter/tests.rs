//! `tests`: tests for `reporter`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;

fn make_result(status: BenchmarkStatus, expected: Option<ExpectedStatus>) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from("/tmp/test.smt2"),
        logic: Some("QF_LIA".to_string()),
        expected_status: expected,
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(100))
}

#[test]
fn test_csv_escape() {
    assert_eq!(csv_escape("hello"), "hello");
    assert_eq!(csv_escape("hello,world"), "\"hello,world\"");
    assert_eq!(csv_escape("say \"hi\""), "\"say \"\"hi\"\"\"");
}

#[test]
fn test_report_generation() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, Some(ExpectedStatus::Sat)),
        make_result(BenchmarkStatus::Unsat, Some(ExpectedStatus::Unsat)),
    ];

    let reporter = Reporter::json();
    let report = reporter.generate_report(&results);

    assert_eq!(report.summary.total, 2);
    assert_eq!(report.summary.sat, 1);
    assert_eq!(report.summary.unsat, 1);
    assert_eq!(report.summary.correct, 2);
}

#[test]
fn test_smtcomp_score() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, Some(ExpectedStatus::Sat)),
        make_result(BenchmarkStatus::Unsat, Some(ExpectedStatus::Unsat)),
        make_result(BenchmarkStatus::Sat, Some(ExpectedStatus::Unsat)), // Wrong
    ];

    let score = SmtCompScore::from_results(&results, Duration::from_secs(60));
    assert_eq!(score.correct, 2);
    assert_eq!(score.wrong, 1);
    assert_eq!(score.score, 1);
    assert!(!score.is_sound());
}

#[test]
fn test_text_report() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, Some(ExpectedStatus::Sat)),
        make_result(BenchmarkStatus::Timeout, None),
    ];

    let reporter = Reporter::text();
    let output = reporter
        .to_string(&results)
        .expect("test operation should succeed");

    assert!(output.contains("Total benchmarks: 2"));
    assert!(output.contains("SAT:"));
    assert!(output.contains("Timeout:"));
}
