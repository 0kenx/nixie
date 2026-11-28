//! `tests`: tests for `memory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_rss_and_peak_returns_nonzero() {
    let (current, peak) = rss_and_peak();
    // The process must use at least some memory.
    assert!(current > 0, "current RSS should be > 0");
    assert!(peak > 0, "peak RSS should be > 0");
}

#[test]
fn test_peak_geq_current() {
    let (current, peak) = rss_and_peak();
    assert!(
        peak >= current,
        "peak ({}) must be >= current ({})",
        peak,
        current
    );
}
