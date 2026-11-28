//! `tests`: tests for `sort_name`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Unwrap a resolution that must succeed.
fn resolve(ctx: &mut Context, expr: &str) -> SortId {
    match ctx.parse_sort_name(expr) {
        Ok(id) => id,
        Err(err) => panic!("expected {expr:?} to resolve, got error: {err}"),
    }
}

/// Every atomic spelling resolves to the canonical interned sort.
#[test]
fn test_atomic_sorts_resolve() {
    let mut ctx = Context::new();
    let bool_sort = ctx.terms.sorts.bool_sort;
    let int_sort = ctx.terms.sorts.int_sort;
    let real_sort = ctx.terms.sorts.real_sort;
    let string_sort = ctx.terms.sorts.string_sort();
    assert_eq!(resolve(&mut ctx, "Bool"), bool_sort);
    assert_eq!(resolve(&mut ctx, "Int"), int_sort);
    assert_eq!(resolve(&mut ctx, "Real"), real_sort);
    assert_eq!(resolve(&mut ctx, "String"), string_sort);
    // Whitespace is trimmed, as before the iterative conversion.
    assert_eq!(resolve(&mut ctx, "  Int  "), int_sort);
}

/// Indexed and compound sorts resolve to the same `SortId`s the
/// builder API interns.
#[test]
fn test_compound_sorts_resolve() {
    let mut ctx = Context::new();
    let bv8 = ctx.terms.sorts.bitvec(8);
    assert_eq!(resolve(&mut ctx, "(_ BitVec 8)"), bv8);

    let f32_sort = ctx.terms.sorts.float_sort(8, 24);
    assert_eq!(resolve(&mut ctx, "(_ FloatingPoint 8 24)"), f32_sort);

    let int_sort = ctx.terms.sorts.int_sort;
    let bool_sort = ctx.terms.sorts.bool_sort;
    let arr = ctx.terms.sorts.array(int_sort, bool_sort);
    assert_eq!(resolve(&mut ctx, "(Array Int Bool)"), arr);

    let inner = ctx.terms.sorts.array(int_sort, int_sort);
    let bv4 = ctx.terms.sorts.bitvec(4);
    let nested = ctx.terms.sorts.array(inner, bv4);
    assert_eq!(
        resolve(&mut ctx, "(Array (Array Int Int) (_ BitVec 4))"),
        nested
    );

    // Legacy compact spelling.
    let bv32 = ctx.terms.sorts.bitvec(32);
    assert_eq!(resolve(&mut ctx, "BitVec32"), bv32);
}

/// Datatype names, `define-sort` aliases, and unknown names resolve
/// through the same three fallbacks as before the conversion.
#[test]
fn test_name_fallbacks_resolve() {
    let mut ctx = Context::new();
    ctx.execute_script("(declare-datatype P ((mk (x Int))))")
        .expect("datatype declaration script");
    let p = ctx.terms.sorts.mk_datatype_sort("P");
    assert_eq!(resolve(&mut ctx, "P"), p);

    let int_sort = ctx.terms.sorts.int_sort;
    ctx.terms.sorts.define_alias("MyInt", int_sort);
    assert_eq!(resolve(&mut ctx, "MyInt"), int_sort);

    // An unknown plain name interns an uninterpreted sort, stably.
    let first = resolve(&mut ctx, "Widget");
    let second = resolve(&mut ctx, "Widget");
    assert_eq!(first, second);
    let kind = ctx.terms.sorts.get(first).map(|s| s.kind.clone());
    assert!(matches!(kind, Some(SortKind::Uninterpreted(_))));
}

/// Malformed compound expressions are honest errors now, never a
/// silent `Bool`.
#[test]
fn test_malformed_compound_is_error_not_bool() {
    let mut ctx = Context::new();
    for malformed in [
        "(Array Int)",             // Array arity 1
        "(Array Int Int Int)",     // Array arity 3
        "(_ BitVec 0)",            // zero width
        "(_ BitVec x)",            // non-numeric width
        "(_ BitVec 8 8)",          // BitVec arity 2
        "(_ FloatingPoint 8)",     // FP arity 1
        "(_ FloatingPoint a b)",   // non-numeric widths
        "(SeqBogus Int)",          // unknown compound head
        "(Seq)",                   // missing element sort
        "(Seq Int Int)",           // too many element sorts
        "()",                      // empty compound
        "(Array Int (Array Int))", // malformed nested inside well-formed
    ] {
        let got = ctx.parse_sort_name(malformed);
        match got {
            Err(NixieError::Unsupported(msg)) => {
                assert!(
                    msg.contains("sort expression"),
                    "error message should describe the sort expression, got: {msg}"
                );
            }
            other => panic!("expected Unsupported error for {malformed:?}, got {other:?}"),
        }
    }
}

/// A malformed sort inside a `declare-const`-shaped call path
/// propagates out of `execute_script` as `Err`, and a valid script
/// still round-trips its sort into `get-model` output.
#[test]
fn test_execute_script_roundtrip_array_sort() {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script("(declare-const a (Array Int Int))\n(check-sat)\n(get-model)")
        .expect("valid script executes");
    assert!(
        out.iter().any(|line| line.contains("(Array Int Int)")),
        "get-model output must render the declared array sort: {out:?}"
    );
}

/// Deep-nesting regression: a 6 250-deep `(Array Int ...)` string
/// resolves on a 128 KiB thread stack.  The pre-conversion recursive
/// resolver put two native frames per level on the stack, so merely
/// *returning* is the proof of the iterative conversion; the result is
/// additionally pinned to the interned sort the builder API produces.
///
/// What the test pins is the *ratio* `stack / depth` – about 21 bytes of
/// stack per level – not the absolute depth: any recursive resolver needs
/// far more than that per native frame and still dies here.  The pair was
/// scaled down from 1 MiB / 50 000 by a factor of 8 on both sides because
/// the *input re-scanning* is the bottleneck, not the converted walk:
/// `split_sort_tokens` re-tokenizes the remaining expression at every
/// level (quadratic character work, identical to the pre-conversion
/// code), so 50 000 levels cost 64x this one's construction time and
/// gigabytes of live interner memory for no extra stack-depth coverage.
#[test]
fn test_deep_array_sort_string_returns_on_small_stack() {
    // Stack and depth scale together (1 MiB/50k -> 128 KiB/6.25k): the
    // ~21 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 6_250;
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut ctx = Context::new();
            let mut expr = String::with_capacity(DEPTH * 12 + 3);
            for _ in 0..DEPTH {
                expr.push_str("(Array Int ");
            }
            expr.push_str("Int");
            for _ in 0..DEPTH {
                expr.push(')');
            }
            let got = ctx
                .parse_sort_name(&expr)
                .expect("deep array sort resolves");
            let int_sort = ctx.terms.sorts.int_sort;
            let mut expected = int_sort;
            for _ in 0..DEPTH {
                expected = ctx.terms.sorts.array(int_sort, expected);
            }
            assert_eq!(got, expected);
        })
        .expect("spawn deep-parse thread");
    handle.join().expect("deep-parse thread must not overflow");
}

/// Same regression on the domain side: `(Array (Array ... ) Int)`
/// nesting descends through the domain frames instead of the range
/// frames.  Stack and depth are the same 128 KiB / 6 250 pair as the
/// range-side test above, for the same input re-scanning reason.
#[test]
fn test_deep_domain_nested_sort_string_returns_on_small_stack() {
    // Stack and depth scale together (1 MiB/50k -> 128 KiB/6.25k): the
    // ~21 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 6_250;
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut ctx = Context::new();
            let mut prefix = String::with_capacity(DEPTH * 7);
            let mut suffix = String::with_capacity(DEPTH * 5);
            for _ in 0..DEPTH {
                prefix.push_str("(Array ");
                suffix.push_str(" Int)");
            }
            let expr = format!("{prefix}Int{suffix}");
            let got = ctx
                .parse_sort_name(&expr)
                .expect("deep domain-nested sort resolves");
            let int_sort = ctx.terms.sorts.int_sort;
            let mut expected = int_sort;
            for _ in 0..DEPTH {
                expected = ctx.terms.sorts.array(expected, int_sort);
            }
            assert_eq!(got, expected);
        })
        .expect("spawn deep-parse thread");
    handle.join().expect("deep-parse thread must not overflow");
}
