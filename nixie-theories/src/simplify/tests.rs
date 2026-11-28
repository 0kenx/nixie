//! `tests`: tests for `simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simplify_unchanged() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    let result = ctx.simplify(term);
    assert_eq!(result, SimplifyResult::Unchanged);
}

#[test]
fn test_add_equality() {
    let mut ctx = SimplifyContext::new();
    let x = TermId::new(1);
    let c = TermId::new(2);

    ctx.add_equality(x, c);

    let result = ctx.simplify(x);
    assert_eq!(result, SimplifyResult::Simplified(c));
}

#[test]
fn test_mark_true() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    ctx.mark_true(term);

    assert!(ctx.is_true(term));
    assert!(!ctx.is_false(term));

    let result = ctx.simplify(term);
    assert_eq!(result, SimplifyResult::True);
}

#[test]
fn test_mark_false() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    ctx.mark_false(term);

    assert!(ctx.is_false(term));
    assert!(!ctx.is_true(term));

    let result = ctx.simplify(term);
    assert_eq!(result, SimplifyResult::False);
}

#[test]
fn test_simplify_and_false() {
    let mut ctx = SimplifyContext::new();
    let t1 = TermId::new(1);
    let t2 = TermId::new(2);

    ctx.mark_false(t1);

    let result = ctx.simplify_and(t1, t2);
    assert_eq!(result, SimplifyResult::False);
}

#[test]
fn test_simplify_and_true() {
    let mut ctx = SimplifyContext::new();
    let t1 = TermId::new(1);
    let t2 = TermId::new(2);

    ctx.mark_true(t1);

    let result = ctx.simplify_and(t1, t2);
    assert_eq!(result, SimplifyResult::Simplified(t2));
}

#[test]
fn test_simplify_and_idempotent() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    let result = ctx.simplify_and(term, term);
    assert_eq!(result, SimplifyResult::Simplified(term));
    assert_eq!(ctx.stats().redundancies_eliminated, 1);
}

#[test]
fn test_simplify_or_true() {
    let mut ctx = SimplifyContext::new();
    let t1 = TermId::new(1);
    let t2 = TermId::new(2);

    ctx.mark_true(t1);

    let result = ctx.simplify_or(t1, t2);
    assert_eq!(result, SimplifyResult::True);
}

#[test]
fn test_simplify_or_false() {
    let mut ctx = SimplifyContext::new();
    let t1 = TermId::new(1);
    let t2 = TermId::new(2);

    ctx.mark_false(t1);

    let result = ctx.simplify_or(t1, t2);
    assert_eq!(result, SimplifyResult::Simplified(t2));
}

#[test]
fn test_simplify_or_idempotent() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    let result = ctx.simplify_or(term, term);
    assert_eq!(result, SimplifyResult::Simplified(term));
    assert_eq!(ctx.stats().redundancies_eliminated, 1);
}

#[test]
fn test_simplify_not_true() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    ctx.mark_true(term);

    let result = ctx.simplify_not(term);
    assert_eq!(result, SimplifyResult::False);
}

#[test]
fn test_simplify_not_false() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    ctx.mark_false(term);

    let result = ctx.simplify_not(term);
    assert_eq!(result, SimplifyResult::True);
}

#[test]
fn test_caching() {
    let mut ctx = SimplifyContext::new();
    let x = TermId::new(1);
    let c = TermId::new(2);

    ctx.add_equality(x, c);

    // First simplification should cache
    let result1 = ctx.simplify(x);
    assert_eq!(result1, SimplifyResult::Simplified(c));
    assert_eq!(ctx.cache_size(), 1);

    // Second simplification should use cache
    let result2 = ctx.simplify(x);
    assert_eq!(result2, SimplifyResult::Simplified(c));
    assert_eq!(ctx.stats().terms_processed, 2);
}

// Audit regression (theories-simplify): the cache was never invalidated
// by later facts. Simplifying a term BEFORE anything is known about it
// caches `Unchanged`; if a fact is learned about that term afterward
// (`mark_true`/`mark_false`/`add_equality`), a later `simplify` call
// must reflect the new fact instead of replaying the stale cached
// `Unchanged` result.
#[test]
fn audit_cache_invalidated_by_mark_true_after_caching_unchanged() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    // Nothing known yet: caches `Unchanged`.
    assert_eq!(ctx.simplify(term), SimplifyResult::Unchanged);

    // Learn a fact about `term` AFTER it was cached.
    ctx.mark_true(term);

    assert_eq!(
        ctx.simplify(term),
        SimplifyResult::True,
        "a fact learned after caching must not be masked by a stale cached result"
    );
}

#[test]
fn audit_cache_invalidated_by_mark_false_after_caching_unchanged() {
    let mut ctx = SimplifyContext::new();
    let term = TermId::new(1);

    assert_eq!(ctx.simplify(term), SimplifyResult::Unchanged);
    ctx.mark_false(term);

    assert_eq!(ctx.simplify(term), SimplifyResult::False);
}

#[test]
fn audit_cache_invalidated_by_add_equality_after_caching_unchanged() {
    let mut ctx = SimplifyContext::new();
    let x = TermId::new(1);
    let c = TermId::new(2);

    assert_eq!(ctx.simplify(x), SimplifyResult::Unchanged);
    ctx.add_equality(x, c);

    assert_eq!(ctx.simplify(x), SimplifyResult::Simplified(c));
}

#[test]
fn test_statistics() {
    let mut ctx = SimplifyContext::new();
    let t1 = TermId::new(1);
    let t2 = TermId::new(2);

    ctx.mark_true(t1);

    // This should trigger constant folding
    ctx.simplify_and(t1, t2);

    let stats = ctx.stats();
    assert!(stats.terms_processed > 0);
    assert!(stats.identities_applied > 0);
}

#[test]
fn test_simplification_rate() {
    let mut ctx = SimplifyContext::new();

    // Add some equalities
    ctx.add_equality(TermId::new(1), TermId::new(10));
    ctx.add_equality(TermId::new(2), TermId::new(20));

    // Simplify - these should simplify
    ctx.simplify(TermId::new(1));
    ctx.simplify(TermId::new(2));

    // Simplify - these should not
    ctx.simplify(TermId::new(3));
    ctx.simplify(TermId::new(4));

    // 2 out of 4 simplified = 50%
    assert!((ctx.stats().simplification_rate() - 0.5).abs() < 0.001);
}

#[test]
fn test_clear() {
    let mut ctx = SimplifyContext::new();

    ctx.add_equality(TermId::new(1), TermId::new(2));
    ctx.mark_true(TermId::new(3));
    ctx.simplify(TermId::new(1));

    assert_ne!(ctx.cache_size(), 0);

    ctx.clear();

    assert_eq!(ctx.cache_size(), 0);
    assert_eq!(ctx.stats().terms_processed, 0);
}

#[test]
fn test_clear_cache() {
    let mut ctx = SimplifyContext::new();

    ctx.add_equality(TermId::new(1), TermId::new(2));
    ctx.simplify(TermId::new(1));

    assert_eq!(ctx.cache_size(), 1);

    ctx.clear_cache();

    assert_eq!(ctx.cache_size(), 0);
    // Stats should remain
    assert_ne!(ctx.stats().terms_processed, 0);
}

#[test]
fn test_simplify_result_methods() {
    let unchanged = SimplifyResult::Unchanged;
    assert!(!unchanged.is_simplified());
    assert_eq!(unchanged.get_term(), None);

    let term = TermId::new(42);
    let simplified = SimplifyResult::Simplified(term);
    assert!(simplified.is_simplified());
    assert_eq!(simplified.get_term(), Some(term));

    let true_result = SimplifyResult::True;
    assert!(true_result.is_simplified());
    assert_eq!(true_result.get_term(), None);

    let false_result = SimplifyResult::False;
    assert!(false_result.is_simplified());
    assert_eq!(false_result.get_term(), None);
}
