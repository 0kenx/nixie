//! `tests`: tests for `memory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_memory_limit_creation() {
    let limit = MemoryLimit::from_gb(4);
    assert_eq!(limit.hard_limit, 4 * 1024 * 1024 * 1024);
    assert_eq!(limit.soft_limit, 2 * 1024 * 1024 * 1024);

    let limit = MemoryLimit::from_mb(512);
    assert_eq!(limit.hard_limit, 512 * 1024 * 1024);
}

#[test]
fn test_memory_limit_builder() {
    let limit = MemoryLimit::from_gb(8)
        .with_soft_limit(4 * 1024 * 1024 * 1024)
        .with_stack_limit(8 * 1024 * 1024);

    assert_eq!(limit.hard_limit, 8 * 1024 * 1024 * 1024);
    assert_eq!(limit.soft_limit, 4 * 1024 * 1024 * 1024);
    assert_eq!(limit.stack_limit, 8 * 1024 * 1024);
}

#[test]
fn test_memory_usage_current() {
    let usage = MemoryUsage::current();
    // Just ensure it doesn't panic
    let _ = usage.format();
}

#[test]
fn test_format_bytes() {
    assert_eq!(format_bytes(500), "500 B");
    assert_eq!(format_bytes(1024), "1.00 KB");
    assert_eq!(format_bytes(1024 * 1024), "1.00 MB");
    assert_eq!(format_bytes(1024 * 1024 * 1024), "1.00 GB");
}

#[test]
fn test_memory_monitor() {
    let limit = MemoryLimit::from_gb(16);
    let mut monitor = MemoryMonitor::new(limit);

    // Take a few samples
    for _ in 0..3 {
        monitor.sample();
    }

    assert_eq!(monitor.samples().len(), 3);

    let peak = monitor.peak_usage();
    let _ = peak.format();

    monitor.clear();
    assert!(monitor.samples().is_empty());
}

#[test]
fn test_memory_limit_checks() {
    let limit = MemoryLimit::from_mb(100);

    let usage = MemoryUsage {
        heap_bytes: 50 * 1024 * 1024,
        rss_bytes: 50 * 1024 * 1024,
        ..Default::default()
    };
    assert!(!usage.exceeds_limit(&limit));

    let usage = MemoryUsage {
        heap_bytes: 150 * 1024 * 1024,
        rss_bytes: 150 * 1024 * 1024,
        ..Default::default()
    };
    assert!(usage.exceeds_limit(&limit));
}
