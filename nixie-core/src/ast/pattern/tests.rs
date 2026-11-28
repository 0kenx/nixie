//! `tests`: tests for `pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_wildcard_pattern() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let pattern = Pattern::Wildcard("a".to_string());

    let subst = match_pattern(&pattern, x, &manager).expect("test operation should succeed");
    assert_eq!(subst.get("a"), Some(&x));
}

#[test]
fn test_bool_const_pattern() {
    let manager = TermManager::new();

    let t = manager.mk_true();
    let f = manager.mk_false();

    let true_pattern = Pattern::BoolConst(true);
    let false_pattern = Pattern::BoolConst(false);

    assert!(match_pattern(&true_pattern, t, &manager).is_some());
    assert!(match_pattern(&false_pattern, f, &manager).is_some());
    assert!(match_pattern(&true_pattern, f, &manager).is_none());
}

#[test]
fn test_int_const_pattern() {
    let mut manager = TermManager::new();

    let five = manager.mk_int(5);
    let pattern = Pattern::IntConst(num_bigint::BigInt::from(5));

    assert!(match_pattern(&pattern, five, &manager).is_some());

    let wrong_pattern = Pattern::IntConst(num_bigint::BigInt::from(10));
    assert!(match_pattern(&wrong_pattern, five, &manager).is_none());
}

#[test]
fn test_not_pattern() {
    let mut manager = TermManager::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let not_p_kind = TermKind::Not(p);
    let not_p = manager.intern(not_p_kind, manager.sorts.bool_sort);

    let pattern = Pattern::Not(Box::new(Pattern::Wildcard("x".to_string())));

    let subst = match_pattern(&pattern, not_p, &manager).expect("test operation should succeed");
    assert_eq!(subst.get("x"), Some(&p));
}

#[test]
fn test_and_pattern() {
    let mut manager = TermManager::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    let and_pq = manager.mk_and([p, q]);

    let pattern = Pattern::And(vec![
        Pattern::Wildcard("a".to_string()),
        Pattern::Wildcard("b".to_string()),
    ]);

    let subst = match_pattern(&pattern, and_pq, &manager).expect("test operation should succeed");
    assert_eq!(subst.get("a"), Some(&p));
    assert_eq!(subst.get("b"), Some(&q));
}

#[test]
fn test_eq_pattern() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let five = manager.mk_int(5);
    let eq = manager.mk_eq(x, five);

    let pattern = Pattern::Eq(
        Box::new(Pattern::Wildcard("var".to_string())),
        Box::new(Pattern::IntConst(num_bigint::BigInt::from(5))),
    );

    let subst = match_pattern(&pattern, eq, &manager).expect("test operation should succeed");
    assert_eq!(subst.get("var"), Some(&x));
}

#[test]
fn test_pattern_instantiation() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let mut subst = Substitution::default();
    subst.insert("a".to_string(), x);

    let pattern = Pattern::Not(Box::new(Pattern::Wildcard("a".to_string())));

    let result =
        instantiate_pattern(&pattern, &subst, &mut manager).expect("test operation should succeed");
    if let Some(result_term) = manager.get(result) {
        assert!(matches!(result_term.kind, TermKind::Not(_)));
    }
}

#[test]
fn test_pattern_rewrite_rule() {
    use super::super::rewriting::RewriteRule;

    let mut manager = TermManager::new();

    // Rule: (not (not ?x)) → ?x
    let lhs = Pattern::Not(Box::new(Pattern::Not(Box::new(Pattern::Wildcard(
        "x".to_string(),
    )))));
    let rhs = Pattern::Wildcard("x".to_string());
    let rule = PatternRewriteRule::new("double_neg", lhs, rhs);

    // Create (not (not p))
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let not_p_kind = TermKind::Not(p);
    let not_p = manager.intern(not_p_kind, manager.sorts.bool_sort);
    let not_not_p_kind = TermKind::Not(not_p);
    let not_not_p = manager.intern(not_not_p_kind, manager.sorts.bool_sort);

    let result = rule.apply(not_not_p, &mut manager);
    assert_eq!(result, Some(p));
}

#[test]
fn test_multiple_wildcards() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let sum = manager.mk_add([x, y]);

    // Pattern: (+ ?a ?b)
    let pattern = Pattern::Add(vec![
        Pattern::Wildcard("a".to_string()),
        Pattern::Wildcard("b".to_string()),
    ]);

    let subst = match_pattern(&pattern, sum, &manager).expect("test operation should succeed");
    assert_eq!(subst.len(), 2);
    assert_eq!(subst.get("a"), Some(&x));
    assert_eq!(subst.get("b"), Some(&y));
}

#[test]
fn test_same_wildcard_twice() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let sum = manager.mk_add([x, x]); // x + x

    // Pattern: (+ ?a ?a) - should match when both args are the same
    let pattern = Pattern::Add(vec![
        Pattern::Wildcard("a".to_string()),
        Pattern::Wildcard("a".to_string()),
    ]);

    let subst = match_pattern(&pattern, sum, &manager);
    assert!(subst.is_some());
    assert_eq!(subst.expect("key should exist in map").get("a"), Some(&x));

    // Try with different arguments
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let sum_xy = manager.mk_add([x, y]);

    let subst2 = match_pattern(&pattern, sum_xy, &manager);
    assert!(subst2.is_none()); // Should not match because x != y
}
