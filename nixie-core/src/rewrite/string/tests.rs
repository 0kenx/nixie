//! `tests`: tests for `string`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn setup() -> (TermManager, RewriteContext, StringRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        StringRewriter::new(),
    )
}

#[test]
fn test_concat_constants() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s1 = manager.mk_string_lit("hello");
    let s2 = manager.mk_string_lit(" world");
    let concat = manager.mk_str_concat(s1, s2);

    let result = rewriter.rewrite(concat, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    if let TermKind::StringLit(s) = &t.kind {
        assert_eq!(s, "hello world");
    } else {
        panic!("Expected StringLit");
    }
}

#[test]
fn test_concat_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let str_sort = manager.sorts.string_sort();
    let x = manager.mk_var("x", str_sort);
    let empty = manager.mk_string_lit("");
    let concat = manager.mk_str_concat(empty, x);

    let result = rewriter.rewrite(concat, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_len_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s = manager.mk_string_lit("hello");
    let len = manager.mk_str_len(s);

    let result = rewriter.rewrite(len, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(5)));
}

#[test]
fn test_contains_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let str_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", str_sort);
    let empty = manager.mk_string_lit("");
    let contains = manager.mk_str_contains(s, empty);

    let result = rewriter.rewrite(contains, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_contains_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s1 = manager.mk_string_lit("hello world");
    let s2 = manager.mk_string_lit("world");
    let contains = manager.mk_str_contains(s1, s2);

    let result = rewriter.rewrite(contains, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_prefix_empty() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let str_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", str_sort);
    let empty = manager.mk_string_lit("");
    let prefix = manager.mk_str_prefixof(empty, s);

    let result = rewriter.rewrite(prefix, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_suffix_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s1 = manager.mk_string_lit("world");
    let s2 = manager.mk_string_lit("hello world");
    let suffix = manager.mk_str_suffixof(s1, s2);

    let result = rewriter.rewrite(suffix, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_indexof_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s1 = manager.mk_string_lit("hello world");
    let s2 = manager.mk_string_lit("world");
    let zero = manager.mk_int(0);
    let indexof = manager.mk_str_indexof(s1, s2, zero);

    let result = rewriter.rewrite(indexof, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(6)));
}

#[test]
fn test_replace_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s = manager.mk_string_lit("hello world");
    let pattern = manager.mk_string_lit("world");
    let replacement = manager.mk_string_lit("rust");
    let replace = manager.mk_str_replace(s, pattern, replacement);

    let result = rewriter.rewrite(replace, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    if let TermKind::StringLit(res) = &t.kind {
        assert_eq!(res, "hello rust");
    } else {
        panic!("Expected StringLit");
    }
}

#[test]
fn test_str_eq_self() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_eq already simplifies eq(x, x) -> true at term creation
    let str_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", str_sort);
    let eq = manager.mk_eq(s, s);

    // Verify the simplification happened at creation time
    let t = manager.get(eq).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_str_to_int_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s = manager.mk_string_lit("42");
    let to_int = manager.mk_str_to_int(s);

    let result = rewriter.rewrite(to_int, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(42)));
}

#[test]
fn test_int_to_str_constant() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let n = manager.mk_int(42);
    let to_str = manager.mk_int_to_str(n);

    let result = rewriter.rewrite(to_str, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    if let TermKind::StringLit(s) = &t.kind {
        assert_eq!(s, "42");
    } else {
        panic!("Expected StringLit");
    }
}

#[test]
fn test_indexof_empty_in_range_constant() {
    // indexof("abc", "", 2) -> 2  (0 <= 2 <= len("abc")=3)
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s = manager.mk_string_lit("abc");
    let empty = manager.mk_string_lit("");
    let start = manager.mk_int(2);
    let indexof = manager.mk_str_indexof(s, empty, start);

    let result = rewriter.rewrite(indexof, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(2)));
}

#[test]
fn test_indexof_empty_out_of_range_constant() {
    // Regression: indexof("abc", "", 10) must fold to -1, per SMT-LIB
    // side condition 0 <= i <= len(s), NOT to 10.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let s = manager.mk_string_lit("abc");
    let empty = manager.mk_string_lit("");
    let start = manager.mk_int(10);
    let indexof = manager.mk_str_indexof(s, empty, start);

    let result = rewriter.rewrite(indexof, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    let t = manager.get(result.term()).expect("term should exist");
    assert!(
        matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(-1)),
        "expected -1 for out-of-range start, got {:?}",
        t.kind
    );
}

#[test]
fn test_indexof_empty_negative_start_constant() {
    // indexof(s, "", -1) must fold to -1 regardless of haystack.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let str_sort = manager.sorts.string_sort();
    let s = manager.mk_var("s", str_sort);
    let empty = manager.mk_string_lit("");
    let start = manager.mk_int(-1);
    let indexof = manager.mk_str_indexof(s, empty, start);

    let result = rewriter.rewrite(indexof, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(-1)));
}

#[test]
fn test_indexof_empty_symbolic_start_not_unconditional() {
    // Regression: indexof(s, "", i) with symbolic i must NOT
    // unconditionally fold to `i` -- the 0<=i<=len(s) side condition
    // must be encoded (e.g. via ite), never dropped.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let str_sort = manager.sorts.string_sort();
    let int_sort = manager.sorts.int_sort;
    let s = manager.mk_var("s", str_sort);
    let i = manager.mk_var("i", int_sort);
    let empty = manager.mk_string_lit("");
    let indexof = manager.mk_str_indexof(s, empty, i);

    let result = rewriter.rewrite(indexof, &mut ctx, &mut manager);
    let t = manager.get(result.term()).expect("term should exist");
    // Must not be the bare variable `i` (that would drop the side
    // condition entirely, e.g. wrongly folding indexof(s,"",-5) to -5).
    assert_ne!(
        result.term(),
        i,
        "symbolic indexof(s, \"\", i) must not collapse to `i` unconditionally"
    );
    // The side condition must be represented explicitly (an Ite guarding
    // the [0, len(s)] range), not silently dropped.
    assert!(
        matches!(t.kind, TermKind::Ite(_, _, _)),
        "expected an Ite encoding the side condition, got {:?}",
        t.kind
    );
}

/// `str.<` / `str.<=` / `str.to_code` / `str.from_code` fold once their
/// operands become constants, via the same `ast::str_fold` rules the term
/// builders use.  The `str.++` operands here are *not* constants at
/// construction time, so this exercises the rewriter path rather than the
/// builder's own fold.
#[test]
fn test_string_order_and_code_folds_after_operands_simplify() {
    use crate::rewrite::CombinedRewriter;

    let mut manager = TermManager::new();
    let mut ctx = RewriteContext::new();
    let mut rewriter = CombinedRewriter::new();

    let a = manager.mk_string_lit("a");
    let b = manager.mk_string_lit("b");
    let ab = manager.mk_str_concat(a, b);
    let ac = manager.mk_string_lit("ac");

    let lt = manager.mk_str_lt(ab, ac);
    assert!(
        matches!(
            manager.get(lt).map(|t| &t.kind),
            Some(TermKind::StrLt(_, _))
        ),
        "the operand is not a literal yet, so the builder must not fold"
    );
    let folded = rewriter.rewrite(lt, &mut ctx, &mut manager);
    assert!(matches!(
        manager.get(folded.term()).map(|t| &t.kind),
        Some(TermKind::True)
    ));

    // `str.to_code` of a concatenation that simplifies to a singleton.
    let empty = manager.mk_string_lit("");
    let a_concat = manager.mk_str_concat(empty, a);
    let to_code = manager.mk_str_to_code(a_concat);
    let folded = rewriter.rewrite(to_code, &mut ctx, &mut manager);
    assert!(matches!(manager.get(folded.term()).map(|t| &t.kind),
                Some(TermKind::IntConst(n)) if n == &BigInt::from(97)));
}
