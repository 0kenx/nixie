//! `tests`: tests for `lazy_eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lazy_evaluator_new() {
    let evaluator = LazyEvaluator::new();
    assert_eq!(evaluator.cache_size(), 0);
    assert_eq!(evaluator.relevant_count(), 0);
    assert_eq!(evaluator.statistics(), (0, 0, 0));
}

#[test]
fn test_lazy_evaluator_mark_relevant() {
    let mut evaluator = LazyEvaluator::new();
    let t1 = TermId::new(10);
    let t2 = TermId::new(20);

    evaluator.mark_relevant(t1);
    assert!(evaluator.is_relevant(t1));
    assert!(!evaluator.is_relevant(t2));

    evaluator.mark_relevant_batch(&[t1, t2]);
    assert!(evaluator.is_relevant(t2));
    assert_eq!(evaluator.relevant_count(), 2);
}

#[test]
fn test_lazy_evaluator_skip_irrelevant() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    // p is not marked relevant, so eval should skip
    let result = evaluator.eval(p, &mut manager);
    assert_eq!(result, p);
    assert_eq!(evaluator.statistics().2, 1); // 1 skipped
}

#[test]
fn test_lazy_evaluator_simplify_constant() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    evaluator.mark_relevant(t);

    let result = evaluator.eval(t, &mut manager);
    assert_eq!(result, t);
    assert_eq!(evaluator.statistics().0, 1); // 1 eval
}

#[test]
fn test_lazy_evaluator_simplify_not() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    let not_t = manager.mk_not(t);
    evaluator.mark_relevant(not_t);
    evaluator.mark_relevant(t);

    let result = evaluator.eval(not_t, &mut manager);
    let f = manager.mk_false();
    assert_eq!(result, f);
}

#[test]
fn test_lazy_evaluator_cache_hit() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    evaluator.mark_relevant(t);

    let _ = evaluator.eval(t, &mut manager);
    let _ = evaluator.eval(t, &mut manager);

    let (evals, hits, _) = evaluator.statistics();
    assert_eq!(evals, 1); // Only evaluated once
    assert_eq!(hits, 1); // One cache hit on second call
}

#[test]
fn test_lazy_evaluator_invalidate() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    evaluator.mark_relevant(t);
    let _ = evaluator.eval(t, &mut manager);
    assert_eq!(evaluator.cache_size(), 1);

    evaluator.invalidate();
    assert_eq!(evaluator.cache_size(), 0);
}

#[test]
fn test_lazy_evaluator_simplify_and() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let and = manager.mk_and(vec![t, p]);

    evaluator.mark_relevant(and);
    evaluator.mark_relevant(t);
    evaluator.mark_relevant(p);

    let result = evaluator.eval(and, &mut manager);
    // (and true p) should simplify to p
    assert_eq!(result, p);
}

#[test]
fn test_lazy_evaluator_simplify_or_with_true() {
    let mut evaluator = LazyEvaluator::new();
    let mut manager = TermManager::new();

    let t = manager.mk_true();
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let or = manager.mk_or(vec![t, p]);

    evaluator.mark_relevant(or);
    evaluator.mark_relevant(t);
    evaluator.mark_relevant(p);

    let result = evaluator.eval(or, &mut manager);
    // (or true p) should simplify to true
    assert_eq!(result, t);
}

#[test]
fn test_lazy_evaluator_clear_relevant() {
    let mut evaluator = LazyEvaluator::new();
    let t1 = TermId::new(10);
    evaluator.mark_relevant(t1);
    assert_eq!(evaluator.relevant_count(), 1);

    evaluator.clear_relevant();
    assert_eq!(evaluator.relevant_count(), 0);
}
