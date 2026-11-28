//! `tests`: tests for `models`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_model_error_display() {
    let err = ModelError::DimensionMismatch {
        expected: 10,
        got: 5,
    };
    assert!(err.to_string().contains("10"));
    assert!(err.to_string().contains("5"));
}
