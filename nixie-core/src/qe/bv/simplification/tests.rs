//! `tests`: tests for `simplification`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simplifier_creation() {
    let simp = BvSimplifier::default_config();
    assert_eq!(simp.stats().constant_foldings, 0);
}

#[test]
fn test_constant_folding_add() {
    let mut simp = BvSimplifier::default_config();

    let term = BvTerm::Add(Box::new(BvTerm::Const(3, 8)), Box::new(BvTerm::Const(5, 8)));

    let result = simp.simplify(&term);

    assert_eq!(result, BvTerm::Const(8, 8));
    assert_eq!(simp.stats().constant_foldings, 1);
}

#[test]
fn test_algebraic_identity_add() {
    let mut simp = BvSimplifier::default_config();

    let var = BvTerm::Var(0, 8);
    let term = BvTerm::Add(Box::new(var.clone()), Box::new(BvTerm::Const(0, 8)));

    let result = simp.simplify(&term);

    assert_eq!(result, var);
    assert_eq!(simp.stats().algebraic_simplifications, 1);
}

#[test]
fn test_and_self() {
    let mut simp = BvSimplifier::default_config();

    let var = BvTerm::Var(0, 8);
    let term = BvTerm::And(Box::new(var.clone()), Box::new(var.clone()));

    let result = simp.simplify(&term);

    assert_eq!(result, var);
    assert_eq!(simp.stats().algebraic_simplifications, 1);
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so a recursive walk over a deep `BvTerm` would abort instead of getting
/// away with the main thread's much larger stack.
fn run_with_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(body)
        .expect("thread spawn should succeed")
        .join()
        .expect("deep-nesting walk must not overflow the stack");
}

/// Build `Neg(Neg(... Var(0, 8) ...))` nested `depth` levels deep.
fn deep_term(depth: usize) -> BvTerm {
    let mut term = BvTerm::Var(0, 8);
    for _ in 0..depth {
        term = BvTerm::Neg(Box::new(term));
    }
    term
}

#[test]
fn test_deep_term_clone_eq_hash_and_drop_are_iterative() {
    run_with_small_stack(|| {
        use core::hash::{Hash, Hasher};
        use std::collections::hash_map::DefaultHasher;

        const DEPTH: usize = 50_000;

        let term = deep_term(DEPTH);
        let copy = term.clone();

        assert!(term == copy);

        let mut h1 = DefaultHasher::new();
        term.hash(&mut h1);
        let mut h2 = DefaultHasher::new();
        copy.hash(&mut h2);
        assert_eq!(h1.finish(), h2.finish());

        // A structurally different term of the same depth must compare
        // unequal without recursing either.
        let mut other = deep_term(DEPTH - 1);
        other = BvTerm::Add(Box::new(other), Box::new(BvTerm::Const(0, 8)));
        assert!(term != other);

        // Both terms are dropped here, on this small stack.
    });
}

#[test]
fn test_deep_term_simplify_is_iterative() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut simp = BvSimplifier::default_config();

        // A 50k-deep `Neg` chain over a constant: every level folds, so the
        // rewrite stays linear and the only thing under test is whether the
        // walk itself survives the depth.
        let mut term = BvTerm::Const(1, 8);
        for _ in 0..DEPTH {
            term = BvTerm::Neg(Box::new(term));
        }

        // Two's-complement negation is an involution, and DEPTH is even.
        let result = simp.simplify(&term);
        assert_eq!(result, BvTerm::Const(1, 8));
        assert_eq!(simp.stats().constant_foldings, DEPTH as u64);
    });
}

#[test]
fn test_hash_distinguishes_shape() {
    use core::hash::{Hash, Hasher};
    use std::collections::hash_map::DefaultHasher;

    fn digest(term: &BvTerm) -> u64 {
        let mut hasher = DefaultHasher::new();
        term.hash(&mut hasher);
        hasher.finish()
    }

    let a = BvTerm::Var(0, 8);
    let b = BvTerm::Var(1, 8);
    let add = BvTerm::Add(Box::new(a.clone()), Box::new(b.clone()));
    let xor = BvTerm::Xor(Box::new(a.clone()), Box::new(b));

    assert_ne!(digest(&add), digest(&xor));
    assert_eq!(digest(&add), digest(&add.clone()));
    assert_ne!(digest(&a), digest(&BvTerm::Var(0, 16)));
}

#[test]
fn test_clone_and_eq_are_structural() {
    let term = BvTerm::Or(
        Box::new(BvTerm::And(
            Box::new(BvTerm::Var(3, 32)),
            Box::new(BvTerm::Const(7, 32)),
        )),
        Box::new(BvTerm::Neg(Box::new(BvTerm::Var(4, 32)))),
    );

    let copy = term.clone();
    assert_eq!(term, copy);
    assert_ne!(term, BvTerm::Const(0, 32));
}

#[test]
fn test_xor_self() {
    let mut simp = BvSimplifier::default_config();

    let var = BvTerm::Var(0, 8);
    let term = BvTerm::Xor(Box::new(var.clone()), Box::new(var));

    let result = simp.simplify(&term);

    assert_eq!(result, BvTerm::Const(0, 8));
    assert_eq!(simp.stats().algebraic_simplifications, 1);
}
