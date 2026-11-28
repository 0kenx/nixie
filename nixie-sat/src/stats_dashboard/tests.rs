//! `tests`: tests for `stats_dashboard`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_stats_dashboard_creation() {
    let solver_stats = SolverStats::default();
    let dashboard = StatsDashboard::new(solver_stats, Duration::from_secs(1));

    assert_eq!(dashboard.wall_time(), Duration::from_secs(1));
    assert_eq!(dashboard.solver_stats().conflicts, 0);
}

#[test]
fn test_format_size() {
    assert_eq!(StatsDashboard::format_size(512), "512 B");
    assert_eq!(StatsDashboard::format_size(2048), "2.00 KB");
    assert_eq!(StatsDashboard::format_size(2 * 1024 * 1024), "2.00 MB");
    assert_eq!(
        StatsDashboard::format_size(3 * 1024 * 1024 * 1024),
        "3.00 GB"
    );
}

#[test]
fn test_format_duration() {
    assert_eq!(
        StatsDashboard::format_duration(Duration::from_millis(500)),
        "0.500s"
    );
    assert_eq!(
        StatsDashboard::format_duration(Duration::from_secs(30)),
        "30.000s"
    );
    assert!(StatsDashboard::format_duration(Duration::from_secs(90)).contains("1m"));
}

#[test]
fn test_rates_calculation() {
    let solver_stats = SolverStats {
        conflicts: 1000,
        decisions: 5000,
        propagations: 10000,
        ..Default::default()
    };

    let dashboard = StatsDashboard::new(solver_stats, Duration::from_secs(1));

    assert_eq!(dashboard.conflicts_per_second(), 1000.0);
    assert_eq!(dashboard.decisions_per_second(), 5000.0);
    assert_eq!(dashboard.props_per_second(), 10000.0);
}

#[test]
fn test_compact_display() {
    let solver_stats = SolverStats::default();
    let dashboard = StatsDashboard::new(solver_stats, Duration::from_secs(1));

    let compact = dashboard.display_compact();
    assert!(compact.contains("Time:"));
    assert!(compact.contains("Conflicts:"));
    assert!(compact.contains("Decisions:"));
}

#[test]
fn test_detailed_display() {
    let solver_stats = SolverStats::default();
    let dashboard = StatsDashboard::new(solver_stats, Duration::from_secs(1));

    let detailed = dashboard.display_detailed();
    assert!(detailed.contains("SOLVER STATISTICS"));
    assert!(detailed.contains("TIMING:"));
    assert!(detailed.contains("SEARCH:"));
}

#[test]
fn test_stats_aggregator() {
    let mut aggregator = StatsAggregator::new();
    assert_eq!(aggregator.num_runs(), 0);

    let stats1 = SolverStats {
        conflicts: 100,
        ..Default::default()
    };
    let dashboard1 = StatsDashboard::new(stats1, Duration::from_secs(1));
    aggregator.add_run(dashboard1);

    let stats2 = SolverStats {
        conflicts: 200,
        ..Default::default()
    };
    let dashboard2 = StatsDashboard::new(stats2, Duration::from_secs(2));
    aggregator.add_run(dashboard2);

    assert_eq!(aggregator.num_runs(), 2);
    assert_eq!(aggregator.avg_conflicts(), 150.0);
    assert_eq!(aggregator.total_conflicts(), 300);
}

#[test]
fn test_aggregator_summary() {
    let aggregator = StatsAggregator::new();
    let summary = aggregator.display_summary();
    assert!(summary.contains("No runs recorded"));

    let mut aggregator = StatsAggregator::new();
    let stats = SolverStats::default();
    let dashboard = StatsDashboard::new(stats, Duration::from_secs(1));
    aggregator.add_run(dashboard);

    let summary = aggregator.display_summary();
    assert!(summary.contains("AGGREGATE STATISTICS"));
    assert!(summary.contains("Total Runs:"));
}
