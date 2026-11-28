//! `tests`: tests for `simplification`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn aggressive_simplifier_handles_same_branch_ite() {
    let mut manager = TermManager::new();
    let cond = manager.mk_var("cond", manager.sorts.bool_sort);
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let ite = manager.mk_ite(cond, x, x);

    let mut simplifier =
        AggressiveSimplifier::new(&mut manager, SimplificationConfig { aggressive: true });
    let simplified = simplifier.simplify_term(ite);

    assert_eq!(simplified, x);
}

#[test]
fn test_simplification_memo_bounded() {
    // Simplifying many distinct terms must not grow the cache unboundedly.
    // The LRU cache is capped at SIMPLIFICATION_MEMO_CAPACITY entries.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let num_terms = SIMPLIFICATION_MEMO_CAPACITY + 200;
    let terms: Vec<TermId> = (0..num_terms)
        .map(|i| manager.mk_var(format!("x_{i}").as_str(), int_sort))
        .collect();

    let mut simplifier =
        AggressiveSimplifier::new(&mut manager, SimplificationConfig { aggressive: false });
    for &term in &terms {
        simplifier.simplify_term(term);
    }

    assert!(
        simplifier.memo_cache.len() <= SIMPLIFICATION_MEMO_CAPACITY,
        "memo cache grew beyond capacity: {} > {}",
        simplifier.memo_cache.len(),
        SIMPLIFICATION_MEMO_CAPACITY,
    );
    let (_, _, evictions) = simplifier.memo_stats();
    assert!(
        evictions > 0,
        "expected LRU evictions when inserting more than capacity"
    );
}

#[test]
fn aggressive_simplifier_deep_term_does_not_overflow_stack() {
    // Regression (wave-1 deferral): simplify_cached used to recurse one
    // AST level per call with no depth limit, mirroring the pre-fix
    // rewrite_bottom_up bug in rewrite/combined.rs. A pathologically deep
    // (but valid) term used to overflow the stack; it must now bail out
    // and return a sound (if only partially simplified) result instead.
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let mut term = x;
    const CHAIN_LEN: usize = 20_000;
    for _ in 0..CHAIN_LEN {
        term = manager.mk_neg(term);
    }

    let mut simplifier =
        AggressiveSimplifier::new(&mut manager, SimplificationConfig { aggressive: true });

    // Must return without stack-overflow/abort.
    let result = simplifier.simplify_term(term);

    // The result must still be a well-formed, retrievable term.
    assert!(simplifier.manager.get(result).is_some());
}

#[test]
fn test_simplification_memo_cache_hit() {
    // Simplifying the same compound term twice should produce a cache hit on the
    // second call.
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let add = manager.mk_add(vec![x, y]);

    let mut simplifier =
        AggressiveSimplifier::new(&mut manager, SimplificationConfig { aggressive: false });

    let result1 = simplifier.simplify_term(add);
    let (hits_before, _, _) = simplifier.memo_stats();

    let result2 = simplifier.simplify_term(add);
    let (hits_after, _, _) = simplifier.memo_stats();

    assert_eq!(result1, result2, "simplification must be deterministic");
    assert!(
        hits_after > hits_before,
        "second call should hit the memo cache (hits: {} -> {})",
        hits_before,
        hits_after,
    );
}
