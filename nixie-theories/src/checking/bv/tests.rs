//! `tests`: tests for `bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_bv_checker_creation() {
    let checker = BvChecker::new();
    assert_eq!(checker.name(), "bitvector");
}
