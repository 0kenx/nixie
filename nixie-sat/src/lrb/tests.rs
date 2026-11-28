//! `tests`: tests for `lrb`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lrb_basic() {
    let mut lrb = LRB::new(10);

    // All variables should be selectable initially
    for _ in 0..10 {
        assert!(lrb.select().is_some());
    }

    // No more variables
    assert!(lrb.select().is_none());
}
