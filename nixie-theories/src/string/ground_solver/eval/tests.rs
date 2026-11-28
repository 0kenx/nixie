//! `tests`: tests for `eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::MAX_EVAL_DEPTH;
use crate::string::eval_ground_bool;
use nixie_core::ast::TermManager;

/// The stack the budget-calibrated regression tests run on: 1 MiB, what an
/// embedder's worker thread typically gets.  A native stack overflow aborts
/// the process, so "the closure returned at all" is itself an assertion.
///
/// Both tests that use this pin their nesting depth against
/// [`MAX_EVAL_DEPTH`], a production constant, so neither those depths nor
/// this stack can be scaled without changing what they mean.
const WORKER_STACK: usize = 1 << 20;

/// The stack the far-past-the-budget test runs on: one eighth of
/// [`WORKER_STACK`], paired with one eighth of the chain length.  Only the
/// ratio -- about one byte of stack per nesting level -- decides what that
/// test detects, while a chain eight times shorter costs proportionally
/// less to build.  Never raise one without the other.
const DEEP_WORKER_STACK: usize = 1 << 17;

/// Run `body` on a fresh thread with `stack_bytes` of stack and return its
/// result.
fn on_stack<T: Send + 'static>(stack_bytes: usize, body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(stack_bytes)
        .spawn(body)
        .expect("spawn worker thread")
        .join()
        .expect("worker thread must return, not abort")
}

/// Run `body` on a fresh 1 MiB thread and return its result.
fn on_worker_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    on_stack(WORKER_STACK, body)
}

/// `(= (str.++ "a" (str.++ "a" … "")) target)` with `levels` nested
/// `str.++` nodes, evaluated as a closed ground formula.
///
/// The chain is built with an iterative loop; a recursive helper would move
/// the stack overflow into the test itself.  `mk_str_concat` does no
/// constant folding, so the nesting really is `levels` deep.
fn concat_chain_equals(levels: usize, target: &str) -> Option<bool> {
    let mut manager = TermManager::new();
    let mut chain = manager.mk_string_lit("");
    let unit = manager.mk_string_lit("a");
    for _ in 0..levels {
        chain = manager.mk_str_concat(unit, chain);
    }
    let expected = manager.mk_string_lit(target);
    let assertion = manager.mk_eq(chain, expected);
    eval_ground_bool(&manager, assertion)
}

/// A `str.++` chain just inside the depth budget is evaluated on the heap
/// and still computes the exact right answer, in both directions.
///
/// The recursive evaluator survived a nesting depth of only 2448 on this
/// stack (~428 bytes per level), so 4000 levels aborted the process.
#[test]
fn deep_concat_chain_evaluates_exactly_on_a_worker_stack() {
    const LEVELS: usize = 4000;

    let (matching, mismatching) = on_worker_stack(|| {
        let target: String = core::iter::repeat_n('a', LEVELS).collect();
        let matching = concat_chain_equals(LEVELS, &target);
        let mismatching = concat_chain_equals(LEVELS, "b");
        (matching, mismatching)
    });

    assert_eq!(matching, Some(true));
    assert_eq!(mismatching, Some(false));
}

/// Past the depth budget the evaluator declines with `None` – the visible
/// outcome of the resource bound – instead of aborting the process on the
/// way there.  Both callers read `None` in the safe direction: no
/// refutation is reported and no model is certified.
#[test]
fn past_the_depth_budget_declines_rather_than_aborting() {
    let levels = MAX_EVAL_DEPTH + 1;
    let decided = on_worker_stack(move || concat_chain_equals(levels, "a"));
    assert_eq!(decided, None);
}

/// A chain far beyond anything the recursive version could reach still
/// returns.  The recursive evaluator managed ~2448 levels per MiB of stack,
/// so ~306 on [`DEEP_WORKER_STACK`]: this is still 400× that.
#[test]
fn a_chain_far_beyond_recursion_still_returns() {
    const LEVELS: usize = 125_000;

    let decided = on_stack(DEEP_WORKER_STACK, || concat_chain_equals(LEVELS, "a"));
    assert_eq!(decided, None);
}

/// Short-circuit semantics survive the conversion: `false ∧ unknown` is
/// still `Some(false)` and `true ∨ unknown` is still `Some(true)`, while
/// the same connectives with only an unknown operand stay undecided.
#[test]
fn connectives_still_short_circuit_past_unknowns() {
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let unknown = manager.mk_var("x", string_sort);
    let empty = manager.mk_string_lit("");
    let unknown_atom = manager.mk_eq(unknown, empty);
    let a = manager.mk_string_lit("a");
    let b = manager.mk_string_lit("b");
    let falsehood = manager.mk_eq(a, b);
    let truth = manager.mk_eq(a, a);

    let conjunction = manager.mk_and([falsehood, unknown_atom]);
    assert_eq!(eval_ground_bool(&manager, conjunction), Some(false));

    let disjunction = manager.mk_or([truth, unknown_atom]);
    assert_eq!(eval_ground_bool(&manager, disjunction), Some(true));

    let undecided = manager.mk_and([truth, unknown_atom]);
    assert_eq!(eval_ground_bool(&manager, undecided), None);
}
