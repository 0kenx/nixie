//! `tests`: tests for `plotting`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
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
fn test_color() {
    let color = Color::new(255, 128, 64);
    assert_eq!(color.to_css(), "rgb(255,128,64)");
}

#[test]
fn test_plot_config() {
    let config = PlotConfig::new("Test Plot")
        .with_size(1024, 768)
        .with_log_y(true);

    assert_eq!(config.width, 1024);
    assert_eq!(config.height, 768);
    assert!(config.log_y);
}

#[test]
fn test_data_series() {
    let points = vec![(1.0, 0.1), (2.0, 0.2), (3.0, 0.3)];
    let series = DataSeries::new("Test", points.clone(), Color::BLUE);

    assert_eq!(series.name, "Test");
    assert_eq!(series.points.len(), 3);
}

#[test]
fn test_svg_plot_generation() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, 100),
        make_result(BenchmarkStatus::Sat, 200),
        make_result(BenchmarkStatus::Sat, 300),
    ];

    let mut plot = SvgPlot::cactus("Test Cactus Plot");
    plot.add_results("Solver A", &results);

    let svg = plot.to_svg().expect("test operation should succeed");
    assert!(svg.contains("<svg"));
    assert!(svg.contains("Test Cactus Plot"));
    assert!(svg.contains("Solver A"));
}

#[test]
fn test_empty_plot_error() {
    let plot = SvgPlot::cactus("Empty Plot");
    assert!(matches!(plot.to_svg(), Err(PlotError::NoData)));
}

#[test]
fn test_multi_solver_cactus() {
    let results_a = vec![
        make_result(BenchmarkStatus::Sat, 100),
        make_result(BenchmarkStatus::Sat, 200),
    ];
    let results_b = vec![
        make_result(BenchmarkStatus::Sat, 150),
        make_result(BenchmarkStatus::Sat, 250),
    ];

    let mut solver_results = HashMap::new();
    solver_results.insert("Solver A".to_string(), results_a);
    solver_results.insert("Solver B".to_string(), results_b);

    let svg =
        generate_cactus_plot(&solver_results, "Comparison").expect("test operation should succeed");
    assert!(svg.contains("Solver A"));
    assert!(svg.contains("Solver B"));
}
