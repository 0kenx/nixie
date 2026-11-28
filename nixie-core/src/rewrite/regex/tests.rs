//! `tests`: tests for `regex`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, RegexRewriter) {
    let manager = TermManager::new();
    let ctx = RewriteContext::new();
    let rewriter = RegexRewriter::new();
    (manager, ctx, rewriter)
}

#[test]
fn test_contains_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);
    let empty = manager.mk_string_lit("");

    let contains = manager.mk_str_contains(s, empty);
    let result = rewriter.rewrite(contains, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_contains_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);

    let contains = manager.mk_str_contains(s, s);
    let result = rewriter.rewrite(contains, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_prefix_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);
    let empty = manager.mk_string_lit("");

    let prefix = manager.mk_str_prefixof(empty, s);
    let result = rewriter.rewrite(prefix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_prefix_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);

    let prefix = manager.mk_str_prefixof(s, s);
    let result = rewriter.rewrite(prefix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_prefix_const() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let hello = manager.mk_string_lit("hello world");
    let prefix = manager.mk_string_lit("hello");

    let is_prefix = manager.mk_str_prefixof(prefix, hello);
    let result = rewriter.rewrite(is_prefix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_prefix_const_false() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let hello = manager.mk_string_lit("hello world");
    let prefix = manager.mk_string_lit("world");

    let is_prefix = manager.mk_str_prefixof(prefix, hello);
    let result = rewriter.rewrite(is_prefix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::False)));
}

#[test]
fn test_suffix_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);
    let empty = manager.mk_string_lit("");

    let suffix = manager.mk_str_suffixof(empty, s);
    let result = rewriter.rewrite(suffix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_suffix_const() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let hello = manager.mk_string_lit("hello world");
    let suffix = manager.mk_string_lit("world");

    let is_suffix = manager.mk_str_suffixof(suffix, hello);
    let result = rewriter.rewrite(is_suffix, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_in_empty_regex() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);

    // Create a dummy regex term and mark it as empty
    let re = manager.mk_var("re", string_sort); // Using string sort as placeholder
    rewriter.mark_empty(re);

    let in_re = manager.mk_str_in_re(s, re);
    let result = rewriter.rewrite(in_re, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::False)));
}

#[test]
fn test_in_full_regex() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);

    // Create a dummy regex term and mark it as full
    let re = manager.mk_var("re", string_sort); // Using string sort as placeholder
    rewriter.mark_full(re);

    let in_re = manager.mk_str_in_re(s, re);
    let result = rewriter.rewrite(in_re, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_not_in_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", string_sort);

    // Create a dummy regex term and mark it as empty
    let re = manager.mk_var("re", string_sort);
    rewriter.mark_empty(re);

    let in_re = manager.mk_str_in_re(s, re);
    let not_in_re = manager.mk_not(in_re);
    let result = rewriter.rewrite(not_in_re, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_classify() {
    let (mut manager, _ctx, mut rewriter) = setup();
    let string_sort = manager.sorts.string_sort();
    let re1 = manager.mk_var("re1", string_sort);
    let re2 = manager.mk_var("re2", string_sort);
    let re3 = manager.mk_var("re3", string_sort);

    rewriter.mark_empty(re1);
    rewriter.mark_full(re2);
    rewriter.mark_epsilon(re3);

    assert_eq!(rewriter.classify(re1, &manager), RegexLang::Empty);
    assert_eq!(rewriter.classify(re2, &manager), RegexLang::Full);
    assert_eq!(rewriter.classify(re3, &manager), RegexLang::Epsilon);
}
