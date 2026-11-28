//! `tests`: tests for `statistics`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::thread;

#[test]
fn test_empty_statistics() {
    let stats = Statistics::new();
    assert_eq!(stats.decisions, 0);
    assert_eq!(stats.propagations, 0);
    assert_eq!(stats.conflicts, 0);
    assert_eq!(stats.restarts, 0);
    assert_eq!(stats.learned_clauses, 0);
    assert_eq!(stats.deleted_clauses, 0);
}

#[test]
fn test_increment_counters() {
    let mut stats = Statistics::new();

    stats.inc_decisions();
    assert_eq!(stats.decisions, 1);

    stats.inc_propagations();
    stats.inc_propagations();
    assert_eq!(stats.propagations, 2);

    stats.inc_conflicts();
    assert_eq!(stats.conflicts, 1);

    stats.inc_restarts();
    assert_eq!(stats.restarts, 1);

    stats.inc_learned_clauses();
    assert_eq!(stats.learned_clauses, 1);

    stats.inc_deleted_clauses();
    assert_eq!(stats.deleted_clauses, 1);
}

#[test]
fn test_add_counters() {
    let mut stats = Statistics::new();

    stats.add_propagations(100);
    assert_eq!(stats.propagations, 100);

    stats.add_learned_clauses(50);
    assert_eq!(stats.learned_clauses, 50);

    stats.add_deleted_clauses(25);
    assert_eq!(stats.deleted_clauses, 25);
}

#[test]
fn test_time_tracking() {
    let mut stats = Statistics::new();

    stats.add_solve_time(Duration::from_secs(1));
    stats.add_preprocess_time(Duration::from_millis(500));
    stats.add_simplify_time(Duration::from_millis(250));

    assert_eq!(stats.solve_time.as_secs(), 1);
    assert_eq!(stats.preprocess_time.as_millis(), 500);
    assert_eq!(stats.simplify_time.as_millis(), 250);
}

#[test]
fn test_memory_tracking() {
    let mut stats = Statistics::new();

    stats.set_memory_used(1024);
    assert_eq!(stats.memory_used, 1024);
    assert_eq!(stats.peak_memory, 1024);

    stats.set_memory_used(2048);
    assert_eq!(stats.memory_used, 2048);
    assert_eq!(stats.peak_memory, 2048);

    // Peak should remain at 2048 even if current usage decreases
    stats.set_memory_used(512);
    assert_eq!(stats.memory_used, 512);
    assert_eq!(stats.peak_memory, 2048);
}

#[test]
fn test_performance_metrics() {
    let mut stats = Statistics::new();

    stats.decisions = 1000;
    stats.propagations = 10000;
    stats.conflicts = 100;
    stats.solve_time = Duration::from_secs(1);

    assert_eq!(stats.decisions_per_second(), 1000.0);
    assert_eq!(stats.propagations_per_second(), 10000.0);
    assert_eq!(stats.conflicts_per_second(), 100.0);
}

#[test]
fn test_format_memory() {
    assert_eq!(Statistics::format_memory(512), "512 B");
    assert_eq!(Statistics::format_memory(1024), "1.00 KB");
    assert_eq!(Statistics::format_memory(1024 * 1024), "1.00 MB");
    assert_eq!(Statistics::format_memory(1024 * 1024 * 1024), "1.00 GB");
    assert_eq!(Statistics::format_memory(1536 * 1024), "1.50 MB");
}

#[test]
fn test_reset() {
    let mut stats = Statistics::new();

    stats.inc_decisions();
    stats.inc_propagations();
    stats.inc_conflicts();
    stats.add_solve_time(Duration::from_secs(1));

    stats.reset();

    assert_eq!(stats.decisions, 0);
    assert_eq!(stats.propagations, 0);
    assert_eq!(stats.conflicts, 0);
    assert_eq!(stats.solve_time, Duration::ZERO);
}

#[test]
fn test_timer() {
    let timer = Timer::start();
    thread::sleep(Duration::from_millis(10));
    let elapsed = timer.elapsed();

    assert!(elapsed >= Duration::from_millis(10));
    assert!(elapsed < Duration::from_millis(100));
}

#[test]
fn test_timer_stop() {
    let timer = Timer::start();
    thread::sleep(Duration::from_millis(10));
    let elapsed = timer.stop();

    assert!(elapsed >= Duration::from_millis(10));
}

#[test]
fn test_display() {
    let mut stats = Statistics::new();
    stats.decisions = 100;
    stats.propagations = 1000;

    let display = format!("{}", stats);
    assert!(display.contains("Decisions:"));
    assert!(display.contains("100"));
    assert!(display.contains("Propagations:"));
    assert!(display.contains("1000"));
}
