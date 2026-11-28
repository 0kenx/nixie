//! `tests`: tests for `bv_rewriter`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let manager = TermManager::default();
    let tactic = BvRewriterTactic::default_config(manager);
    assert_eq!(tactic.stats().terms_rewritten, 0);
}

#[test]
fn test_config_default() {
    let config = BvRewriterConfig::default();
    assert!(config.enable_algebraic);
    assert!(config.enable_structural);
    assert!(config.enable_bit_tricks);
}

#[test]
fn test_stats() {
    let manager = TermManager::default();
    let mut tactic = BvRewriterTactic::default_config(manager);

    tactic.stats.algebraic_rewrites = 10;
    tactic.stats.structural_rewrites = 5;

    assert_eq!(tactic.stats().algebraic_rewrites, 10);
    assert_eq!(tactic.stats().structural_rewrites, 5);

    tactic.reset_stats();
    assert_eq!(tactic.stats().algebraic_rewrites, 0);
}

#[test]
fn test_clear_cache() {
    let manager = TermManager::default();
    let mut tactic = BvRewriterTactic::default_config(manager);

    tactic.cache.insert(TermId(0), TermId(1));
    assert!(!tactic.cache.is_empty());

    tactic.clear_cache();
    assert!(tactic.cache.is_empty());
}

// Regression tests for the data-corruption bug where every
// reconstruct_* helper returned the arbitrary sentinel `TermId(0)`
// instead of a real reconstructed (or simplified) term.

#[test]
fn test_rewrite_add_zero_returns_original_term() {
    let mut manager = TermManager::default();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let zero = manager.mk_bitvec(0u64, 8);
    let add = manager.mk_bv_add(x, zero);

    let mut tactic = BvRewriterTactic::default_config(manager);
    let result = tactic.rewrite(add);

    assert_ne!(result, TermId(0));
    assert_eq!(result, x);
}

#[test]
fn test_rewrite_and_self_returns_original_term() {
    let mut manager = TermManager::default();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let and_term = manager.mk_bv_and(x, x);

    let mut tactic = BvRewriterTactic::default_config(manager);
    let result = tactic.rewrite(and_term);

    assert_ne!(result, TermId(0));
    assert_eq!(result, x);
}

#[test]
fn test_rewrite_generic_add_reconstructs_valid_bv_term() {
    let mut manager = TermManager::default();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let y = manager.mk_var("y", bv8);
    let add = manager.mk_bv_add(x, y);

    let mut tactic = BvRewriterTactic::default_config(manager);
    let result = tactic.rewrite(add);

    // Must not be the old data-corrupting sentinel.
    assert_ne!(result, TermId(0));
    // Must be exactly the (interned) reconstructed addition term.
    let expected = tactic.manager.mk_bv_add(x, y);
    assert_eq!(result, expected);
}

#[test]
fn test_rewrite_xor_self_returns_zero_constant() {
    let mut manager = TermManager::default();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let xor_term = manager.mk_bv_xor(x, x);

    let mut tactic = BvRewriterTactic::default_config(manager);
    let result = tactic.rewrite(xor_term);

    assert_ne!(result, TermId(0));
    let term = tactic
        .manager
        .get(result)
        .expect("rewritten term must exist");
    match &term.kind {
        TermKind::BitVecConst { value, width } => {
            assert!(value.is_zero());
            assert_eq!(*width, 8);
        }
        other => panic!("expected BitVecConst 0, got {other:?}"),
    }
}

#[test]
fn test_is_bv_all_ones_detection() {
    let mut manager = TermManager::default();
    let all_ones = manager.mk_bitvec(0xFFu64, 8);
    let not_all_ones = manager.mk_bitvec(0x0Fu64, 8);
    let tactic = BvRewriterTactic::default_config(manager);

    assert!(tactic.is_bv_all_ones(all_ones));
    assert!(!tactic.is_bv_all_ones(not_all_ones));
}

#[test]
fn test_rewrite_and_with_all_ones_returns_other_operand() {
    let mut manager = TermManager::default();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let all_ones = manager.mk_bitvec(0xFFu64, 8);
    let and_term = manager.mk_bv_and(x, all_ones);

    let mut tactic = BvRewriterTactic::default_config(manager);
    let result = tactic.rewrite(and_term);

    assert_ne!(result, TermId(0));
    assert_eq!(result, x);
}
