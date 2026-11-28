//! `tests`: tests for `context`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_empty_context() {
    let ctx = Context::new();
    assert!(ctx.is_empty());
    assert_eq!(ctx.num_scopes(), 1);
    assert_eq!(ctx.num_assertions(), 0);
}

#[test]
fn test_assert() {
    let mut ctx = Context::new();

    ctx.assert(TermId(1));
    ctx.assert(TermId(2));

    assert!(!ctx.is_empty());
    assert_eq!(ctx.num_assertions(), 2);
    assert_eq!(ctx.assertions(), &[TermId(1), TermId(2)]);
}

#[test]
fn test_push_pop() {
    let mut ctx = Context::new();

    // Base level: add assertions 1, 2
    ctx.assert(TermId(1));
    ctx.assert(TermId(2));
    assert_eq!(ctx.num_scopes(), 1);

    // Push scope 1: add assertion 3
    ctx.push();
    ctx.assert(TermId(3));
    assert_eq!(ctx.num_scopes(), 2);
    assert_eq!(ctx.num_assertions(), 3);

    // Push scope 2: add assertion 4
    ctx.push();
    ctx.assert(TermId(4));
    assert_eq!(ctx.num_scopes(), 3);
    assert_eq!(ctx.num_assertions(), 4);

    // Pop scope 2
    assert!(ctx.pop());
    assert_eq!(ctx.num_scopes(), 2);
    assert_eq!(ctx.num_assertions(), 3);
    assert_eq!(ctx.assertions(), &[TermId(1), TermId(2), TermId(3)]);

    // Pop scope 1
    assert!(ctx.pop());
    assert_eq!(ctx.num_scopes(), 1);
    assert_eq!(ctx.num_assertions(), 2);
    assert_eq!(ctx.assertions(), &[TermId(1), TermId(2)]);

    // Cannot pop base scope
    assert!(!ctx.pop());
    assert_eq!(ctx.num_scopes(), 1);
    assert_eq!(ctx.num_assertions(), 2);
}

#[test]
fn test_reset() {
    let mut ctx = Context::new();

    ctx.assert(TermId(1));
    ctx.push();
    ctx.assert(TermId(2));

    ctx.reset();

    assert!(ctx.is_empty());
    assert_eq!(ctx.num_scopes(), 1);
    assert_eq!(ctx.num_assertions(), 0);
}

#[test]
fn test_current_scope_assertions() {
    let mut ctx = Context::new();

    ctx.assert(TermId(1));
    ctx.push();
    ctx.assert(TermId(2));
    ctx.assert(TermId(3));

    let current = ctx.current_scope_assertions();
    assert_eq!(current, &[TermId(2), TermId(3)]);
}

#[test]
fn test_named_context() {
    let mut ctx = NamedContext::new();

    ctx.assert_named(TermId(1), Some("a1".to_string()));
    ctx.assert(TermId(2));
    ctx.assert_named(TermId(3), Some("a3".to_string()));

    assert_eq!(ctx.num_assertions(), 3);

    let by_name = ctx.get_by_name("a1");
    assert_eq!(by_name, vec![TermId(1)]);

    let by_name = ctx.get_by_name("a3");
    assert_eq!(by_name, vec![TermId(3)]);
}

#[test]
fn test_named_context_push_pop() {
    let mut ctx = NamedContext::new();

    ctx.assert_named(TermId(1), Some("base".to_string()));
    ctx.push();
    ctx.assert_named(TermId(2), Some("scope1".to_string()));
    ctx.push();
    ctx.assert_named(TermId(3), Some("scope2".to_string()));

    assert_eq!(ctx.num_assertions(), 3);

    ctx.pop();
    assert_eq!(ctx.num_assertions(), 2);
    assert!(ctx.get_by_name("scope2").is_empty());

    ctx.pop();
    assert_eq!(ctx.num_assertions(), 1);
    assert!(ctx.get_by_name("scope1").is_empty());
}

#[test]
fn test_assert_many() {
    let mut ctx = Context::new();

    ctx.assert_many(vec![TermId(1), TermId(2), TermId(3)]);

    assert_eq!(ctx.num_assertions(), 3);
    assert_eq!(ctx.assertions(), &[TermId(1), TermId(2), TermId(3)]);
}

#[test]
fn test_named_assertion_helpers() {
    let unnamed = NamedAssertion::unnamed(TermId(1));
    assert_eq!(unnamed.name, None);

    let named = NamedAssertion::named(TermId(2), "test");
    assert_eq!(named.name, Some("test".to_string()));
}
