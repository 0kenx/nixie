//! `tests`: tests for `qe_lite_arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_qe_lite_creation() {
    let qe = QeLiteArith::default_config();
    assert_eq!(qe.stats().quantifiers_eliminated, 0);
}

#[test]
fn test_config_defaults() {
    let config = QeLiteArithConfig::default();
    assert!(config.enable_easy_elim);
    assert!(config.enable_projection);
}
