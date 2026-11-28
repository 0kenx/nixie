//! `tests`: tests for `dt2bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = Dt2BvTactic::default_config();
    assert_eq!(tactic.stats().datatypes_encoded, 0);
}

#[test]
fn test_encode_constructor() {
    let mut tactic = Dt2BvTactic::default_config();

    tactic.encode_constructor(0, 4); // 4 constructors
    tactic.encode_constructor(1, 4);

    assert_eq!(tactic.stats().constructors_encoded, 2);

    let encoding0 = tactic
        .get_encoding(0)
        .expect("test operation should succeed");
    let encoding1 = tactic
        .get_encoding(1)
        .expect("test operation should succeed");

    assert_eq!(encoding0.code, 0);
    assert_eq!(encoding1.code, 1);
    assert_eq!(encoding0.width, 2); // log2(4) = 2
}

#[test]
fn test_encoding_width() {
    let mut tactic = Dt2BvTactic::default_config();

    tactic.encode_constructor(0, 8); // 8 constructors

    let encoding = tactic
        .get_encoding(0)
        .expect("test operation should succeed");
    assert_eq!(encoding.width, 3); // log2(8) = 3
}

#[test]
fn test_reset() {
    let mut tactic = Dt2BvTactic::default_config();

    tactic.encode_constructor(0, 4);
    assert_eq!(tactic.stats().constructors_encoded, 1);

    tactic.reset();
    assert_eq!(tactic.stats().constructors_encoded, 0);
    assert!(tactic.encodings.is_empty());
}
