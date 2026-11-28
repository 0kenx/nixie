//! `tests`: tests for `rewrite`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[derive(Debug)]
struct IdentityRewriter;

impl Rewriter for IdentityRewriter {
    fn rewrite(
        &mut self,
        term: TermId,
        _ctx: &mut RewriteContext,
        _manager: &mut TermManager,
    ) -> RewriteResult {
        RewriteResult::Unchanged(term)
    }

    fn name(&self) -> &str {
        "identity"
    }

    fn can_handle(&self, _term: TermId, _manager: &TermManager) -> bool {
        true
    }
}

#[test]
fn test_rewrite_result() {
    let term = TermId(1);
    let unchanged = RewriteResult::Unchanged(term);
    assert!(!unchanged.was_rewritten());
    assert_eq!(unchanged.term(), term);

    let new_term = TermId(2);
    let rewritten = RewriteResult::Rewritten(new_term);
    assert!(rewritten.was_rewritten());
    assert_eq!(rewritten.term(), new_term);
}

#[test]
fn test_rewrite_context() {
    let mut ctx = RewriteContext::new();
    let term1 = TermId(1);
    let term2 = TermId(2);

    // Cache miss initially
    assert!(ctx.lookup(term1).is_none());
    assert_eq!(ctx.stats().cache_misses, 1);

    // Insert and lookup
    ctx.insert(term1, term2);
    assert_eq!(ctx.lookup(term1), Some(term2));
    assert_eq!(ctx.stats().cache_hits, 1);

    // Test depth tracking
    assert!(ctx.enter());
    assert_eq!(ctx.depth(), 1);
    ctx.exit();
    assert_eq!(ctx.depth(), 0);
}

#[test]
fn test_rewrite_stats() {
    let mut stats = RewriteStats::new();

    stats.record_rule("test_rule");
    assert_eq!(stats.rewrites_applied, 1);
    assert_eq!(stats.rule_applications.get("test_rule"), Some(&1));

    stats.cache_hits = 10;
    stats.cache_misses = 5;
    assert!((stats.cache_hit_rate() - 0.666).abs() < 0.01);
}

#[test]
fn test_composite_rewriter() {
    let mut manager = TermManager::new();
    let mut ctx = RewriteContext::new();

    let mut composite = CompositeRewriter::new("composite");
    composite.add(IdentityRewriter);

    let term = manager.mk_true();
    let result = composite.rewrite(term, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_iterating_rewriter() {
    let mut manager = TermManager::new();
    let mut ctx = RewriteContext::new();

    let mut iterating = IteratingRewriter::new(IdentityRewriter, 10);

    let term = manager.mk_true();
    let result = iterating.rewrite(term, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(ctx.stats().iterations, 1);
}
