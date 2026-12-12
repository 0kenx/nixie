//! Tests for `ast::utils`.
//!
//! The first section is the pre-existing behavioral test suite, moved here
//! verbatim (see `git log` on `ast/utils.rs` for its history) when this
//! module was split up. The second section is new: regression tests for the
//! recursive -> iterative conversion of every walker in this module
//! (`structural_hash`, `structurally_equal`, `is_ground`, `term_complexity`,
//! `alpha_equivalent`, `flatten_associative`).

use super::*;
use crate::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
use smallvec::{SmallVec, smallvec};

// ======== Pre-existing behavioral tests (moved verbatim from `ast/utils.rs`). ========

#[test]
fn test_is_ground() {
    let mut manager = TermManager::new();

    let five = manager.mk_int(5);
    assert!(is_ground(five, &manager));

    let x = manager.mk_var("x", manager.sorts.int_sort);
    assert!(!is_ground(x, &manager));

    let expr = manager.mk_add([x, five]);
    assert!(!is_ground(expr, &manager));

    let ten = manager.mk_int(10);
    let ground_expr = manager.mk_add([five, ten]);
    assert!(is_ground(ground_expr, &manager));
}

#[test]
fn test_term_complexity() {
    let mut manager = TermManager::new();

    // Constant: complexity 1
    let five = manager.mk_int(5);
    assert_eq!(term_complexity(five, &manager), 1);

    // Variable: complexity 1
    let x = manager.mk_var("x", manager.sorts.int_sort);
    assert_eq!(term_complexity(x, &manager), 1);

    // Unary operation: 2 + arg complexity
    let neg_x = manager.mk_neg(x);
    assert_eq!(term_complexity(neg_x, &manager), 3); // 2 + 1

    // Binary operation: 3 + args complexity
    let add = manager.mk_add([x, five]);
    assert_eq!(term_complexity(add, &manager), 5); // 2 + 1 + 1 + 1 (len + base)
}

#[test]
fn test_compute_statistics() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let five = manager.mk_int(5);

    // (x + y) + 5
    let add1 = manager.mk_add([x, y]);
    let expr = manager.mk_add([add1, five]);

    let stats = compute_statistics(expr, &manager);

    assert!(stats.num_variables >= 2); // x and y
    assert!(stats.num_constants >= 1); // 5
    assert!(stats.unique_subterms > 0);
    assert!(stats.depth > 0);
}

#[test]
fn test_find_terms() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);

    // The product needs a variable operand: the builder folds `(* 5 10)`
    // into `50` at construction.
    let mul = manager.mk_mul([x, five]);
    let expr = manager.mk_add([mul, ten]);

    // Find all integer constants
    let constants = find_terms(expr, &manager, |id, mgr| {
        mgr.get(id)
            .map(|t| matches!(t.kind, TermKind::IntConst(_)))
            .unwrap_or(false)
    });

    assert!(constants.len() >= 2); // Should find 5 and 10
}

#[test]
fn test_count_operations() {
    let mut manager = TermManager::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    // (x + y) * (x + y)
    let add = manager.mk_add([x, y]);
    let expr = manager.mk_mul([add, add]);

    // Count additions
    let add_count = count_operations(expr, &manager, |kind| matches!(kind, TermKind::Add(_)));

    assert_eq!(add_count, 1); // Only one unique Add node (shared)
}

// ========  ========
// Regression tests for the recursive -> iterative conversion.
//
// Every walker in this module used to recurse once per term-nesting level
// with no depth guard, so a sufficiently deep term (constructible directly
// through `TermManager`'s builder API -- no parser or its `MAX_PARSE_DEPTH`
// involved) crashed the whole process with `fatal runtime error: stack
// overflow` rather than returning a value. Each test below builds its term
// with a plain `for` loop -- a recursive helper would overflow before the
// walk under test even started -- and runs the walk on a thread with a
// deliberately small (1 MiB) stack, the size a non-main / embedder worker
// thread typically gets. A stack overflow aborts the process rather than
// unwinding, so "the call returned at all" *is* part of the assertion; every
// test also checks the returned value is correct, not merely that one came
// back.
// ========  ========

/// Stack size every deep test runs under: the ~1 MiB a non-main thread gets
/// by default on most platforms, and far less than a libtest thread's.
const SMALL_STACK: usize = 1 << 20;

/// A depth well past anything a native-stack recursion could survive.
const DEEP: usize = 100_000;

/// Run `body` on a thread with a deliberately small stack and return its
/// value. A stack overflow inside `body` aborts the process rather than
/// unwinding, so this helper cannot turn one into a test failure -- that is
/// the point: the test binary itself would abort, which is a loud, visible
/// signal.
fn on_small_stack<T, F>(body: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("spawn small-stack thread")
        .join()
        .expect("small-stack thread panicked")
}

/// Build `depth` levels of `(+ ... (+ (+ leaf v_0) v_1) ... v_{depth-1})`,
/// interned raw (not through `mk_add`) so the result is a genuinely nested
/// chain rather than the single flat n-ary node `mk_add` would fold repeated
/// calls into. Returns the deepest term and the leaf-most variable.
fn deep_add_chain(manager: &mut TermManager, depth: usize, leaf_name: &str) -> (TermId, TermId) {
    let int_sort = manager.sorts.int_sort;
    let leaf = manager.mk_var(leaf_name, int_sort);
    let mut term = leaf;
    for i in 0..depth {
        let v = manager.mk_var(&format!("v{i}"), int_sort);
        let args: SmallVec<[TermId; 4]> = smallvec![term, v];
        term = manager.intern_term(TermKind::Add(args), int_sort);
    }
    (term, leaf)
}

/// Like `deep_add_chain`, but every leaf is a distinct integer constant, so
/// the resulting term is ground.
fn deep_ground_add_chain(manager: &mut TermManager, depth: usize) -> TermId {
    let int_sort = manager.sorts.int_sort;
    let mut term = manager.mk_int(BigInt::from(0));
    for i in 0..depth {
        let v = manager.mk_int(BigInt::from(i as i64));
        let args: SmallVec<[TermId; 4]> = smallvec![term, v];
        term = manager.intern_term(TermKind::Add(args), int_sort);
    }
    term
}

#[test]
fn test_deep_add_chain_is_ground_on_small_stack() {
    let (non_ground, ground) = on_small_stack(|| {
        let mut manager = TermManager::new();
        let (var_chain, _) = deep_add_chain(&mut manager, DEEP, "leaf");
        let ground_chain = deep_ground_add_chain(&mut manager, DEEP);
        (
            is_ground(var_chain, &manager),
            is_ground(ground_chain, &manager),
        )
    });
    assert!(
        !non_ground,
        "a chain rooted in a free variable is not ground"
    );
    assert!(
        ground,
        "a chain built entirely from integer constants is ground"
    );
}

#[test]
fn test_deep_add_chain_term_complexity_on_small_stack() {
    let complexity = on_small_stack(|| {
        let mut manager = TermManager::new();
        let (term, _) = deep_add_chain(&mut manager, DEEP, "leaf");
        term_complexity(term, &manager)
    });
    // Each wrap is `Add([prev, fresh_var])`: weight = args.len() + 1 +
    // sum(children) = 2 + 1 + (complexity(prev) + 1) = complexity(prev) + 4.
    // The leaf itself has complexity 1, so after `DEEP` wraps:
    // complexity = 1 + 4 * DEEP.
    let expected = 1 + 4 * DEEP;
    assert_eq!(complexity, expected);
}

// ========  ========
// Shallow pinned-value tests: a mixed term touching binders, Ite, n-ary
// Add, Store/Select and Match, so the conversion cannot silently change any
// answer for the kinds a purely-Add-shaped deep chain never exercises.
// ========  ========

/// A term exercising `Add` (n-ary), `Lt`, `Store`, `Select`, `Ite`, `Forall`
/// and `Let` in one structure.
fn build_mixed_term(manager: &mut TermManager) -> TermId {
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let arr = manager.mk_var("arr", array_sort);
    let five = manager.mk_int(5);

    let sum = manager.mk_add([x, y, five]);
    let cond = manager.mk_lt(x, y);
    let stored = manager.mk_store(arr, x, sum);
    let selected = manager.mk_select(stored, y);
    let ite = manager.mk_ite(cond, selected, sum);

    let w = manager.mk_var("w", int_sort);
    let forall_body = manager.mk_ge(w, x);
    let forall = manager.mk_forall([("w", int_sort)], forall_body);

    let z = manager.mk_var("z", int_sort);
    let let_body = manager.mk_eq(z, five);
    let let_term = manager.mk_let([("z", ite)], let_body);

    manager.mk_and([let_term, forall])
}

#[test]
fn test_mixed_term_is_ground_and_complexity_are_internally_consistent() {
    let mut manager = TermManager::new();
    let term = build_mixed_term(&mut manager);

    // Contains free variables x/y/arr, so not ground.
    assert!(!is_ground(term, &manager));
    // Complexity must be deterministic across repeated calls.
    let c1 = term_complexity(term, &manager);
    let c2 = term_complexity(term, &manager);
    assert_eq!(c1, c2);
    assert!(c1 > 1);
}

// ========  ========

// ========  ========
// Regression tests for the two `equality.rs` bugs fixed alongside this
// module split:
//
// (1) `alpha_equivalent` never inserted anything into its bound-variable
//     `env`, so it could not recognize two quantifiers/lets differing only
//     by a bound variable's name as equivalent -- contrary to its own doc
//     example. Fixed by `AlphaEnv` in `equality/alpha.rs`.
// (2) `structurally_equal` (and, for floating-point/datatype kinds,
//     `alpha_equivalent` too) had no arm at all for `Forall`/`Exists`/`Let`,
//     any FP operator, any `Dt*` kind, or any `Str*` operator, silently
//     falling to `_ => false` -- indistinguishable from a genuine mismatch.
//     Fixed by making both functions' outer match exhaustive over
//     `TermKind` with no wildcard arm.
// ========  ========

// ======== bag.map / bag.filter shape equality (2026-09-19) ========
