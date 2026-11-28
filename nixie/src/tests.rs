//! `tests`: tests for `lib`, kept in a file of their own so the
//! production module holds no test code (issue #64).

#[test]
fn test_version() {
    assert!(!super::VERSION.is_empty());
}
