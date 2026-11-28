//! `tests`: tests for `ci_integration`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;
use std::time::Duration;

fn make_result(name: &str, status: BenchmarkStatus, correct: Option<bool>) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/{}", name)),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    let mut result = SingleResult::new(&meta, status, Duration::from_millis(100));
    result.correct = correct;
    result
}

#[test]
fn test_ci_config_builder() {
    let config = CiConfig::new(CiSystem::GitHubActions)
        .with_benchmark_dir("tests/benchmarks")
        .with_timeout(120)
        .with_logics(vec!["QF_LIA".to_string()])
        .with_baseline("baseline.json");

    assert_eq!(config.system, CiSystem::GitHubActions);
    assert_eq!(config.benchmark_dir, "tests/benchmarks");
    assert_eq!(config.timeout_secs, 120);
    assert!(config.baseline_file.is_some());
}

#[test]
fn test_github_actions_generation() {
    let config = CiConfig::new(CiSystem::GitHubActions);
    let generator = CiConfigGenerator::new(config);
    let yaml = generator.generate().expect("test operation should succeed");

    assert!(yaml.contains("name: SMT Benchmark Tests"));
    assert!(yaml.contains("cargo build --release"));
    assert!(yaml.contains("upload-artifact"));
}

#[test]
fn test_shell_script_generation() {
    let config = CiConfig::new(CiSystem::Shell);
    let generator = CiConfigGenerator::new(config);
    let script = generator.generate().expect("test operation should succeed");

    assert!(script.contains("#!/bin/bash"));
    assert!(script.contains("cargo build --release"));
}

#[test]
fn test_junit_xml_generation() {
    let results = vec![
        make_result("pass.smt2", BenchmarkStatus::Sat, Some(true)),
        make_result("fail.smt2", BenchmarkStatus::Sat, Some(false)),
    ];

    let xml = generate_junit_xml(&results, "SMT Tests");

    assert!(xml.contains("testsuite"));
    assert!(xml.contains("tests=\"2\""));
    assert!(xml.contains("failures=\"1\""));
    assert!(xml.contains("pass.smt2"));
}

#[test]
fn test_github_summary_generation() {
    let results = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, Some(true)),
        make_result("b.smt2", BenchmarkStatus::Unsat, Some(true)),
    ];

    let md = generate_github_summary(&results);

    assert!(md.contains("## SMT Benchmark Results"));
    assert!(md.contains("Solved"));
    assert!(md.contains("100.0%"));
}
