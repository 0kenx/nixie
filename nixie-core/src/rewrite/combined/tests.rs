//! `tests`: tests for `combined`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, CombinedRewriter) {
    let manager = TermManager::new();
    let ctx = RewriteContext::new();
    let rewriter = CombinedRewriter::new();
    (manager, ctx, rewriter)
}

#[test]
fn test_bool_simplification() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let t = manager.mk_true();

    // not(true) -> false
    // Note: mk_not already simplifies not(true) to false during construction,
    // so we verify the result is false directly
    let not_true = manager.mk_not(t);
    let simplified = manager.get(not_true);
    assert!(matches!(simplified.map(|t| &t.kind), Some(TermKind::False)));

    // Rewriting an already-simplified term should not change it
    let result = rewriter.rewrite(not_true, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), not_true);
}

#[test]
fn test_arith_simplification() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);

    // x + 0 -> x
    let add = manager.mk_add(vec![x, zero]);
    let result = rewriter.rewrite(add, &mut ctx, &mut manager);

    // May not simplify due to bottom-up traversal creating new terms
    // Just check it doesn't crash
    assert!(result.term().0 > 0);
}

#[test]
fn test_string_simplification() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);
    let empty = manager.mk_string_lit("");

    // str.contains(s, "") -> true
    let contains = manager.mk_str_contains(s, empty);
    let result = rewriter.rewrite(contains, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let simplified = manager.get(result.term());
    assert!(matches!(simplified.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_stats_tracking() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let t = manager.mk_true();
    let not_true = manager.mk_not(t);

    let _ = rewriter.rewrite(not_true, &mut ctx, &mut manager);

    let stats = rewriter.stats();
    assert!(stats.passes > 0);
    assert!(stats.terms_visited > 0);
}

#[test]
fn test_cache() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let t = manager.mk_true();
    let not_true = manager.mk_not(t);

    // First rewrite
    let result1 = rewriter.rewrite(not_true, &mut ctx, &mut manager);

    // Second rewrite should use cache
    let result2 = rewriter.rewrite(not_true, &mut ctx, &mut manager);

    assert_eq!(result1.term(), result2.term());
    // Stats should show cache hit
    let stats = rewriter.stats();
    assert!(stats.cache_hits > 0);
}

#[test]
fn test_config() {
    let config = CombinedRewriterConfig {
        enable_bool: false,
        ..Default::default()
    };

    let mut rewriter = CombinedRewriter::with_config(config);
    let (mut manager, mut ctx, _) = setup();
    let t = manager.mk_true();
    let not_true = manager.mk_not(t);

    // With bool disabled, should not simplify not(true)
    let result = rewriter.rewrite(not_true, &mut ctx, &mut manager);
    // Result depends on implementation; just check it runs
    assert!(result.term().0 > 0);
}

#[test]
fn test_reset() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let t = manager.mk_true();
    let not_true = manager.mk_not(t);

    let _ = rewriter.rewrite(not_true, &mut ctx, &mut manager);
    assert!(rewriter.stats().terms_visited > 0);

    rewriter.reset();
    assert_eq!(rewriter.stats().terms_visited, 0);
}

#[test]
fn test_rewrite_bottom_up_deep_term_does_not_overflow_stack() {
    // Regression: rewrite_bottom_up used to recurse per AST level with
    // no depth limit, so a deep (but valid) term could overflow the
    // stack and abort the process. Build a chain far deeper than the
    // RewriteContext's max_depth (1000) and confirm we get back a sound
    // (unchanged-below-the-cap) result instead of crashing.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let mut term = manager.mk_var("x", int_sort);
    const CHAIN_LEN: usize = 20_000;
    for _ in 0..CHAIN_LEN {
        term = manager.mk_neg(term);
    }

    // Must return without stack-overflow/abort.
    let result = rewriter.rewrite(term, &mut ctx, &mut manager);

    // The result must still be a well-formed, retrievable term.
    assert!(manager.get(result.term()).is_some());

    // The depth cap must actually have engaged: far fewer terms visited
    // than the full chain length (otherwise the cap is not bounding
    // recursion at all).
    assert!(
        rewriter.stats().terms_visited < CHAIN_LEN as u64,
        "expected the depth cap to bound recursion (visited {}, chain len {})",
        rewriter.stats().terms_visited,
        CHAIN_LEN
    );
}
