//! `tests`: tests for `dashboard`, kept in a file of their own so the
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
fn test_dashboard_config() {
    let config = DashboardConfig::new("Test Dashboard")
        .with_refresh(30)
        .with_dark_theme();

    assert_eq!(config.title, "Test Dashboard");
    assert_eq!(config.refresh_interval, 30);
    assert_eq!(config.theme, "dark");
}

#[test]
fn test_dashboard_data() {
    let results = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Unsat, 200),
        make_result("c.smt2", BenchmarkStatus::Timeout, 60000),
    ];

    let data = DashboardData::from_results(&results, 10);

    assert_eq!(data.summary.total, 3);
    assert_eq!(data.recent_results.len(), 3);
    assert!(!data.cactus_data.is_empty());
}

#[test]
fn test_dashboard_generation() {
    let results = vec![
        make_result("a.smt2", BenchmarkStatus::Sat, 100),
        make_result("b.smt2", BenchmarkStatus::Unsat, 200),
    ];

    let config = DashboardConfig::new("Test");
    let generator = DashboardGenerator::new(config);
    let html = generator
        .generate(&results)
        .expect("test operation should succeed");

    assert!(html.contains("<!DOCTYPE html>"));
    assert!(html.contains("Test"));
    assert!(html.contains("cactusChart"));
}

#[test]
fn test_dark_theme() {
    let results = vec![make_result("a.smt2", BenchmarkStatus::Sat, 100)];

    let config = DashboardConfig::new("Dark Test").with_dark_theme();
    let generator = DashboardGenerator::new(config);
    let html = generator
        .generate(&results)
        .expect("test operation should succeed");

    assert!(html.contains("#1a1a2e")); // Dark theme color
}

#[test]
fn test_auto_refresh() {
    let results = vec![make_result("a.smt2", BenchmarkStatus::Sat, 100)];

    let config = DashboardConfig::new("Refresh Test").with_refresh(60);
    let generator = DashboardGenerator::new(config);
    let html = generator
        .generate(&results)
        .expect("test operation should succeed");

    assert!(html.contains("http-equiv=\"refresh\""));
    assert!(html.contains("content=\"60\""));
}
