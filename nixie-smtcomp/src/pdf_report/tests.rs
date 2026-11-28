//! `tests`: tests for `pdf_report`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::{BenchmarkStatus, SingleResult};
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;
use std::time::Duration;

fn make_result(logic: &str, status: BenchmarkStatus, time_ms: u64, id: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/bench_{}_{}.smt2", logic, id)),
        logic: Some(logic.to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

fn assert_pdf_magic(path: &Path, min_size: u64) {
    let bytes = fs::read(path).expect("read generated pdf");
    assert!(
        bytes.starts_with(b"%PDF-"),
        "missing %PDF- magic; first bytes: {:?}",
        bytes.get(..8)
    );
    let size = bytes.len() as u64;
    assert!(
        size >= min_size,
        "pdf smaller than expected: {} < {}",
        size,
        min_size
    );
}

#[test]
fn test_pdf_report_minimal() {
    let path = std::env::temp_dir().join("nixie_pdf_test_minimal.pdf");
    let _ = fs::remove_file(&path);

    let report = PdfReport::from_runs(&[]);
    report
        .write(&path)
        .expect("minimal pdf should write successfully");

    assert_pdf_magic(&path, 1024);

    let _ = fs::remove_file(&path);
}

#[test]
fn test_pdf_report_multi_logic() {
    let path = std::env::temp_dir().join("nixie_pdf_test_multi_logic.pdf");
    let _ = fs::remove_file(&path);

    let mut results: Vec<SingleResult> = Vec::new();
    for id in 0..4 {
        results.push(make_result("QF_LIA", BenchmarkStatus::Sat, 100 + id, id));
        results.push(make_result("QF_BV", BenchmarkStatus::Unsat, 200 + id, id));
        results.push(make_result("QF_LRA", BenchmarkStatus::Timeout, 60_000, id));
    }

    let config = PdfReportConfig::new("Nixie Multi-Logic PDF Test")
        .with_solver("Nixie-test", env!("CARGO_PKG_VERSION"))
        .with_max_detail_rows(50);

    let report = PdfReport::from_runs_with_config(&results, config);
    report
        .write(&path)
        .expect("multi-logic pdf should write successfully");

    assert_pdf_magic(&path, 2048);

    let _ = fs::remove_file(&path);
}

#[test]
fn test_pdf_report_generator_write_to_file() {
    let path = std::env::temp_dir().join("nixie_pdf_test_generator_api.pdf");
    let _ = fs::remove_file(&path);

    let results = vec![
        make_result("QF_LIA", BenchmarkStatus::Sat, 10, 1),
        make_result("QF_LIA", BenchmarkStatus::Unsat, 20, 2),
    ];
    let config = PdfReportConfig::default();
    let generator = PdfReportGenerator::new(config);
    generator
        .write_to_file(&results, &path)
        .expect("generator should write pdf");

    assert_pdf_magic(&path, 1024);

    let _ = fs::remove_file(&path);
}

#[test]
fn test_truncate_helper() {
    assert_eq!(truncate("short", 10), "short");
    assert_eq!(truncate("verylongstring", 5).chars().count(), 5);
}
