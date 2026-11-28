//! `tests`: tests for `macros`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::{TermKind, TermManager};

#[test]
fn test_is_ground_constant() {
    let manager = TermManager::new();
    let term = manager.mk_true();
    assert!(utils::is_ground(term, &manager));
}

/// A literal is a leaf, so its depth is `0`.
///
/// This expectation used to be `1`: the retired local walk fell through
/// its catch-all arm for `True` (as it did for every kind outside its
/// five-arm whitelist) and returned `1`, i.e. it counted nodes rather
/// than nesting levels -- and inconsistently at that, since its own
/// `unwrap_or(0)` leaf convention for an empty n-ary operator implied
/// `0`. `TermManager::term_depth`, which `utils::term_depth` now
/// delegates to, is the convention used everywhere else in the
/// workspace: leaves are depth `0`.
#[test]
fn test_term_depth_constant() {
    let manager = TermManager::new();
    let term = manager.mk_true();
    assert_eq!(utils::term_depth(term, &manager), 0);
}

#[test]
fn test_term_size_constant() {
    let manager = TermManager::new();
    let term = manager.mk_true();
    assert_eq!(utils::term_size(term, &manager), 1);
}

#[test]
fn test_free_vars_constant() {
    let manager = TermManager::new();
    let term = manager.mk_true();
    let vars = utils::free_vars(term, &manager);
    assert_eq!(vars.len(), 0);
}

// ======== Regression tests for the silent-fallthrough bugs ========

#[test]
fn is_ground_rejects_arithmetic_containing_a_variable() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let sum = m.mk_add([x, one]);
    assert!(!utils::is_ground(sum, &m), "(+ x 1) is not ground");
}

#[test]
fn is_ground_rejects_bitvector_containing_a_variable() {
    let mut m = TermManager::new();
    let bv8 = m.sorts.bitvec(8);
    let x = m.mk_var("x", bv8);
    let one = m.mk_bitvec(1, 8);
    let sum = m.mk_bv_add(x, one);
    assert!(!utils::is_ground(sum, &m), "(bvadd x #x01) is not ground");
}

#[test]
fn is_ground_accepts_a_closed_quantifier() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let zero = m.mk_int(0);
    let body = m.mk_gt(x, zero);
    let forall = m.mk_forall([("x", int_sort)], body);
    assert!(
        utils::is_ground(forall, &m),
        "(forall ((x Int)) (> x 0)) has no free variables"
    );
}

#[test]
fn is_ground_rejects_a_quantifier_with_a_free_variable() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int_sort);
    let z = m.mk_var("z", int_sort);
    let body = m.mk_apply("P", [x, z], bool_sort);
    let forall = m.mk_forall([("x", int_sort)], body);
    assert!(
        !utils::is_ground(forall, &m),
        "(forall ((x Int)) (P x z)) has z free"
    );
}

#[test]
fn free_vars_ignores_bound_variables_but_reports_free_ones() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int_sort);
    let z = m.mk_var("z", int_sort);
    let body = m.mk_apply("P", [x, z], bool_sort);
    let forall = m.mk_forall([("x", int_sort)], body);

    let vars = utils::free_vars(forall, &m);
    let names: Vec<&str> = vars.iter().map(|&s| m.resolve_str(s)).collect();
    assert_eq!(names, vec!["z"], "only z is free; x is bound");
}

#[test]
fn free_vars_finds_variables_under_a_bitvector_operator() {
    let mut m = TermManager::new();
    let bv8 = m.sorts.bitvec(8);
    let x = m.mk_var("x", bv8);
    let one = m.mk_bitvec(1, 8);
    let sum = m.mk_bv_add(x, one);
    let vars = utils::free_vars(sum, &m);
    let names: Vec<&str> = vars.iter().map(|&s| m.resolve_str(s)).collect();
    assert_eq!(names, vec!["x"]);
}

#[test]
fn free_vars_finds_variables_under_ite_and_let() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int_sort);
    let y = m.mk_var("y", int_sort);
    // A non-constant condition: `mk_ite` folds a literal condition away.
    let cond = m.mk_var("b", bool_sort);
    let ite = m.mk_ite(cond, x, y);
    let mut names: Vec<String> = utils::free_vars(ite, &m)
        .iter()
        .map(|&s| m.resolve_str(s).to_string())
        .collect();
    names.sort();
    assert_eq!(
        names,
        vec!["b".to_string(), "x".to_string(), "y".to_string()]
    );

    // (let ((a x)) (> a 0)) -- `x` is free, `a` is bound.
    let a = m.mk_var("a", int_sort);
    let zero = m.mk_int(0);
    let body = m.mk_gt(a, zero);
    let let_term = m.mk_let([("a", x)], body);
    let names: Vec<String> = utils::free_vars(let_term, &m)
        .iter()
        .map(|&s| m.resolve_str(s).to_string())
        .collect();
    assert_eq!(names, vec!["x".to_string()]);
}

#[test]
fn substitute_replaces_under_a_bitvector_operator() {
    let mut m = TermManager::new();
    let bv8 = m.sorts.bitvec(8);
    let x = m.mk_var("x", bv8);
    let y = m.mk_var("y", bv8);
    let one = m.mk_bitvec(1, 8);
    let sum = m.mk_bv_add(x, one);

    let x_name = m.intern_str("x");
    let mut subst = FxHashMap::default();
    subst.insert(x_name, y);
    let result = utils::substitute(sum, &subst, &mut m);

    let expected = m.mk_bv_add(y, one);
    assert_eq!(result, expected, "x must be replaced inside the bvadd");
}

#[test]
fn substitute_under_a_binder_avoids_capture() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int_sort);
    let z = m.mk_var("z", int_sort);
    let body = m.mk_apply("P", [x, z], bool_sort);
    let forall = m.mk_forall([("x", int_sort)], body);

    // (forall ((x Int)) (P x z))[z := x]: the bound x must be renamed.
    let z_name = m.intern_str("z");
    let mut subst = FxHashMap::default();
    subst.insert(z_name, x);
    let result = utils::substitute(forall, &subst, &mut m);

    let kind = m
        .get(result)
        .map(|t| t.kind.clone())
        .expect("result term must exist");
    let TermKind::Forall {
        vars,
        body: new_body,
        ..
    } = kind
    else {
        panic!("expected a Forall, got {kind:?}");
    };
    let (renamed, sort) = vars
        .first()
        .map(|&(name, sort)| (m.resolve_str(name).to_string(), sort))
        .expect("exactly one bound variable");
    assert_ne!(renamed, "x", "the bound x must be alpha-renamed");
    let fresh = m.mk_var(&renamed, sort);
    let expected_body = m.mk_apply("P", [fresh, x], bool_sort);
    assert_eq!(new_body, expected_body);
}

#[test]
fn term_depth_sees_through_an_unlisted_operator() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let sum = m.mk_add([x, one]);
    let zero = m.mk_int(0);
    let cmp = m.mk_gt(sum, zero); // (> (+ x 1) 0)
    assert_eq!(
        utils::term_depth(cmp, &m),
        2,
        "Gt over an Add must be deeper than the Add alone"
    );
}

#[test]
fn term_size_sees_through_an_unlisted_operator() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let sum = m.mk_add([x, one]);
    assert_eq!(utils::term_size(sum, &m), 3, "(+ x 1) has three nodes");
}

/// Run `f` to completion on a dedicated thread with a 128 KiB stack --
/// deliberately far smaller than the default main-thread stack.
///
/// A stack overflow aborts the whole process rather than failing one
/// test gracefully, so for the deep-nesting test below the call
/// *returning at all* is itself part of the assertion.
///
/// This stack and the depth below were scaled down together by a factor
/// of 8 (from 1 MiB / 100 000).  The pin is the ~10 bytes of stack per
/// nesting level, not the absolute depth, and the smaller pair keeps the
/// interned terms out of swap.  Never raise one without the other.
fn run_on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

#[test]
fn utils_survive_a_deeply_nested_term_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;

    let (ground, depth, size, free, substituted) = run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        // f(f(f(...f(x)...))) -- uninterpreted application never folds.
        let mut chain = x;
        for _ in 0..DEPTH {
            chain = m.mk_apply("f", [chain], int_sort);
        }
        let x_name = m.intern_str("x");
        let mut subst = FxHashMap::default();
        subst.insert(x_name, y);
        (
            utils::is_ground(chain, &m),
            utils::term_depth(chain, &m),
            utils::term_size(chain, &m),
            utils::free_vars(chain, &m).len(),
            utils::substitute(chain, &subst, &mut m) != chain,
        )
    });

    assert!(!ground);
    assert_eq!(depth, DEPTH);
    assert_eq!(size, DEPTH + 1);
    assert_eq!(free, 1);
    assert!(substituted);
}
