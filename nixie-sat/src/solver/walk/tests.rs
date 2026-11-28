//! `tests`: tests for `walk`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_fit_cb_value_matches_table() {
    assert!((fit_cb_value(0.0) - 2.0).abs() < 1e-12);
    assert!((fit_cb_value(3.0) - 2.5).abs() < 1e-12);
    assert!((fit_cb_value(7.0) - 7.4).abs() < 1e-12);
    assert!((fit_cb_value(100.0) - 7.4).abs() < 1e-12);
    // Midpoint between 4 and 5 interpolates between 2.85 and 3.70.
    assert!((fit_cb_value(4.5) - (2.85 + 3.70) / 2.0).abs() < 1e-12);
    // Monotone over the whole range.
    let mut prev = 0.0;
    let mut size = 0.0;
    while size <= 8.0 {
        assert!(fit_cb_value(size) >= prev);
        prev = fit_cb_value(size);
        size += 0.25;
    }
}
