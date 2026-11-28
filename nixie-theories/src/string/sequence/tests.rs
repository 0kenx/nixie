//! `tests`: tests for `sequence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The stack the small-stack regressions below run on: a scaled-down model
/// of an embedder's worker thread.
///
/// This constant and [`DEEP_NESTING`] are scaled **together**, and only
/// their ratio -- about 21 bytes of stack per nesting level -- decides what
/// those tests detect. A recursive walk needs tens of bytes per frame at
/// the very least, so it still overflows; an iterative one uses O(1) native
/// stack, so it still returns. Never raise one without the other.
const WORKER_STACK: usize = 1 << 17;

/// Nesting depth paired with [`WORKER_STACK`].
const DEEP_NESTING: usize = 6_250;

#[test]
fn test_eval_deeply_nested_alternating_chain_small_stack() {
    // `eval_seq` and `eval_int` are mutually recursive, so a chain that
    // alternates between the two sides nests one activation per level.
    // Both return concrete values (`SeqResult` / `Option<i64>`) with no
    // "too deep" variant, so the only correct fix is an explicit stack.
    // Run on a deliberately small (128 KiB) stack: a stack overflow aborts
    // the process, so "the thread returned at all" is part of the
    // assertion.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let depth = DEEP_NESTING;

            // unit(len(unit(len(... "a" ...)))) -- `len` of a one-character
            // string is 1, and `unit(1)` is again a one-byte character, so
            // the value is stable at every level.
            let mut expr = SeqExpr::Literal("a".to_string());
            for _ in 0..depth {
                expr = SeqExpr::Unit(Box::new(IntExpr::Length(Box::new(expr))));
            }

            let evaluator = SeqEvaluator::new();
            assert_eq!(
                evaluator.eval_int(&IntExpr::Length(Box::new(expr))),
                Some(1)
            );
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deeply nested sequence expression must not overflow a 128 KiB stack");
}

#[test]
fn test_eval_deep_concat_chain_small_stack() {
    // The other shape: a left-leaning `concat` spine, evaluated for its
    // concrete string value.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let depth = DEEP_NESTING;
            let mut expr = SeqExpr::Literal(String::new());
            for _ in 0..depth {
                expr = SeqExpr::Concat(vec![expr, SeqExpr::Literal("x".to_string())]);
            }

            let evaluator = SeqEvaluator::new();
            match evaluator.eval_seq(&expr) {
                SeqResult::String(s) => assert_eq!(s.len(), depth),
                other => panic!("expected a concrete string, got {:?}", other),
            }
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep concat spine must not overflow a 128 KiB stack");
}

#[test]
fn test_deep_clone_eq_and_drop_small_stack() {
    // The derived recursive `Clone`/`PartialEq`/`Hash` were the last
    // remaining native-stack walks over this mutually recursive pair once
    // `Drop` was made iterative; each would overflow on an expression
    // deep enough to build. Run on a deliberately small (128 KiB) stack: a
    // stack overflow aborts the process, so "the thread returned at all"
    // is part of the assertion.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let depth = DEEP_NESTING;

            // Alternates between the two sides, like
            // `test_eval_deeply_nested_alternating_chain_small_stack`
            // above, so both `SeqExpr::clone`/`eq` and
            // `IntExpr::clone`/`eq` are exercised at depth.
            let mut expr = SeqExpr::Literal("a".to_string());
            for _ in 0..depth {
                expr = SeqExpr::Unit(Box::new(IntExpr::Length(Box::new(expr))));
            }

            let cloned = expr.clone();
            assert_eq!(expr, cloned);

            drop(expr);
            drop(cloned);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle.join().expect(
            "cloning, comparing and dropping a deeply nested sequence expression must not overflow a 128 KiB stack",
        );
}

#[test]
fn test_eval_symbolic_operand_propagates() {
    // Semantic pin for the rewritten reducers: an unassigned variable makes
    // the whole enclosing expression symbolic rather than a wrong concrete
    // value, and operand order is preserved.
    let evaluator = SeqEvaluator::new();
    let expr = SeqExpr::Concat(vec![
        SeqExpr::Literal("a".to_string()),
        SeqExpr::Var(7),
        SeqExpr::Literal("b".to_string()),
    ]);
    assert_eq!(evaluator.eval_seq(&expr), SeqResult::Symbolic(expr.clone()));

    let mut assigned = SeqEvaluator::new();
    assigned.set_string(7, "MID".to_string());
    assert_eq!(
        assigned.eval_seq(&expr),
        SeqResult::String("aMIDb".to_string())
    );
}

#[test]
fn test_eval_int_sub_operand_order() {
    // `sub(a, b)` must not be evaluated as `sub(b, a)`.
    let mut evaluator = SeqEvaluator::new();
    evaluator.set_int(0, 10);
    evaluator.set_int(1, 4);
    let expr = IntExpr::Sub(Box::new(IntExpr::Var(0)), Box::new(IntExpr::Var(1)));
    assert_eq!(evaluator.eval_int(&expr), Some(6));
}

#[test]
fn test_eval_literal() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_seq(&SeqExpr::Literal("hello".to_string()));
    assert_eq!(result, SeqResult::String("hello".to_string()));
}

#[test]
fn test_eval_concat() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::Concat(vec![
        SeqExpr::Literal("hello".to_string()),
        SeqExpr::Literal(" world".to_string()),
    ]);
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("hello world".to_string()));
}

#[test]
fn test_eval_extract() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::Extract(
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(IntExpr::Literal(1)),
        Box::new(IntExpr::Literal(3)),
    );
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("ell".to_string()));
}

#[test]
fn test_eval_replace() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::Replace(
        Box::new(SeqExpr::Literal("hello hello".to_string())),
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(SeqExpr::Literal("world".to_string())),
    );
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("world hello".to_string()));
}

#[test]
fn test_eval_replace_all() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::ReplaceAll(
        Box::new(SeqExpr::Literal("hello hello".to_string())),
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(SeqExpr::Literal("world".to_string())),
    );
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("world world".to_string()));
}

#[test]
fn test_eval_at() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::At(
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(IntExpr::Literal(1)),
    );
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("e".to_string()));
}

#[test]
fn test_eval_reverse() {
    let eval = SeqEvaluator::new();
    let expr = SeqExpr::Reverse(Box::new(SeqExpr::Literal("hello".to_string())));
    let result = eval.eval_seq(&expr);
    assert_eq!(result, SeqResult::String("olleh".to_string()));
}

#[test]
fn test_eval_length() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_int(&IntExpr::Length(Box::new(SeqExpr::Literal(
        "hello".to_string(),
    ))));
    assert_eq!(result, Some(5));
}

#[test]
fn test_eval_indexof() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_int(&IntExpr::IndexOf(
        Box::new(SeqExpr::Literal("hello world".to_string())),
        Box::new(SeqExpr::Literal("world".to_string())),
        Box::new(IntExpr::Literal(0)),
    ));
    assert_eq!(result, Some(6));
}

#[test]
fn test_eval_indexof_not_found() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_int(&IntExpr::IndexOf(
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(SeqExpr::Literal("world".to_string())),
        Box::new(IntExpr::Literal(0)),
    ));
    assert_eq!(result, Some(-1));
}

#[test]
fn test_eval_to_code() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_int(&IntExpr::ToCode(Box::new(SeqExpr::Literal(
        "A".to_string(),
    ))));
    assert_eq!(result, Some(65));
}

#[test]
fn test_eval_unit() {
    let eval = SeqEvaluator::new();
    let result = eval.eval_seq(&SeqExpr::Unit(Box::new(IntExpr::Literal(65))));
    assert_eq!(result, SeqResult::String("A".to_string()));
}

#[test]
fn test_string_builder_random() {
    let mut builder = StringBuilder::new();
    let s = builder.random_string(10);
    assert_eq!(s.len(), 10);
}

#[test]
fn test_string_builder_containing() {
    let mut builder = StringBuilder::new();
    let s = builder.string_containing("test", 20);
    assert!(s.contains("test"));
    assert!(s.len() >= 20);
}

#[test]
fn test_string_builder_prefix() {
    let mut builder = StringBuilder::new();
    let s = builder.string_with_prefix("hello", 10);
    assert!(s.starts_with("hello"));
    assert_eq!(s.len(), 10);
}

#[test]
fn test_string_builder_suffix() {
    let mut builder = StringBuilder::new();
    let s = builder.string_with_suffix("world", 10);
    assert!(s.ends_with("world"));
    assert_eq!(s.len(), 10);
}

#[test]
fn test_rewriter_concat() {
    let mut rewriter = SeqRewriter::new();
    let expr = SeqExpr::Concat(vec![
        SeqExpr::Literal("hello".to_string()),
        SeqExpr::Literal(" ".to_string()),
        SeqExpr::Literal("world".to_string()),
    ]);
    let result = rewriter.simplify(expr);
    assert_eq!(result, SeqExpr::Literal("hello world".to_string()));
}

#[test]
fn test_rewriter_extract() {
    let mut rewriter = SeqRewriter::new();
    let expr = SeqExpr::Extract(
        Box::new(SeqExpr::Literal("hello".to_string())),
        Box::new(IntExpr::Literal(1)),
        Box::new(IntExpr::Literal(3)),
    );
    let result = rewriter.simplify(expr);
    assert_eq!(result, SeqExpr::Literal("ell".to_string()));
}

#[test]
fn test_rewriter_reverse_reverse() {
    let mut rewriter = SeqRewriter::new();
    let expr = SeqExpr::Reverse(Box::new(SeqExpr::Reverse(Box::new(SeqExpr::Var(1)))));
    let result = rewriter.simplify(expr);
    assert_eq!(result, SeqExpr::Var(1));
}

#[test]
fn test_constraint_gen() {
    let mut cgen = SeqConstraintGen::new();
    let var_id = cgen.fresh_int_var();
    cgen.gen_indexof(
        &SeqExpr::Var(0),
        &SeqExpr::Literal("test".to_string()),
        &IntExpr::Literal(0),
        var_id,
    );
    assert!(!cgen.constraints().is_empty());
}
