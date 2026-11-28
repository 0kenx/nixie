//! `tests`: tests for `card2bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = Card2BvTactic::new();
    assert_eq!(tactic.stats().constraints_encoded, 0);
}

#[test]
fn test_fresh_bv_var() {
    let mut tactic = Card2BvTactic::new();

    let v1 = tactic.fresh_bv_var(4);
    let v2 = tactic.fresh_bv_var(8);

    assert_ne!(v1.id, v2.id);
    assert_eq!(v1.width, 4);
    assert_eq!(v2.width, 8);
}

#[test]
fn test_encode_at_most() {
    let mut tactic = Card2BvTactic::new();

    let lits = vec![1, 2, 3, 4];
    let constraint = CardinalityConstraint::AtMost { lits, k: 2 };

    let result = tactic.encode(&constraint);

    assert!(!result.aux_vars.is_empty());
    assert_eq!(tactic.stats().constraints_encoded, 1);
}

#[test]
fn test_encode_exactly() {
    let mut tactic = Card2BvTactic::new();

    let lits = vec![1, 2, 3];
    let constraint = CardinalityConstraint::Exactly { lits, k: 2 };

    let result = tactic.encode(&constraint);

    assert_eq!(result.metadata.strategy, EncodingStrategy::Mixed);
}

#[test]
fn test_unary_strategy() {
    let config = Card2BvConfig {
        use_unary: true,
        use_binary: false,
        unary_threshold: 1.0, // Always unary
        max_cardinality: 10000,
    };

    let mut tactic = Card2BvTactic::with_config(config);

    let lits = vec![1, 2, 3, 4, 5];
    let constraint = CardinalityConstraint::AtMost { lits, k: 2 };

    let result = tactic.encode(&constraint);

    assert_eq!(result.metadata.strategy, EncodingStrategy::Unary);
    assert_eq!(tactic.stats().unary_encodings, 1);
}

#[test]
fn test_binary_strategy() {
    let config = Card2BvConfig {
        use_unary: false,
        use_binary: true,
        unary_threshold: 0.0, // Always binary
        max_cardinality: 10000,
    };

    let mut tactic = Card2BvTactic::with_config(config);

    let lits = vec![1, 2, 3, 4, 5, 6, 7, 8];
    let constraint = CardinalityConstraint::AtMost { lits, k: 3 };

    let result = tactic.encode(&constraint);

    assert_eq!(result.metadata.strategy, EncodingStrategy::Binary);
    assert_eq!(tactic.stats().binary_encodings, 1);
}

#[test]
fn test_encode_at_least() {
    let mut tactic = Card2BvTactic::new();

    let lits = vec![1, 2, 3, 4];
    let constraint = CardinalityConstraint::AtLeast { lits, k: 3 };

    let result = tactic.encode(&constraint);

    assert!(!result.aux_vars.is_empty());
}

#[test]
fn test_trivial_encoding() {
    let mut tactic = Card2BvTactic::new();

    let lits = vec![1; 20000]; // Exceeds max_cardinality
    let result = tactic.encode_trivial(&lits, 10000);

    assert_eq!(result.aux_vars.len(), 0);
}
