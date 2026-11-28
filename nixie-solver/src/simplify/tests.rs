//! `tests`: tests for `simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simplify_not() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    // not(true) => false
    let t = manager.mk_true();
    let not_t = manager.mk_not(t);
    let result = simplifier.simplify(not_t, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::False
    ));

    // not(false) => true
    let f = manager.mk_false();
    let not_f = manager.mk_not(f);
    let result = simplifier.simplify(not_f, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::True
    ));
}

#[test]
fn test_simplify_and() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // and(x, true) => x
    let and_x_true = manager.mk_and([x, t]);
    let result = simplifier.simplify(and_x_true, &mut manager);
    assert_eq!(result, x);

    // and(x, false) => false
    let and_x_false = manager.mk_and([x, f]);
    let result = simplifier.simplify(and_x_false, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::False
    ));
}

#[test]
fn test_simplify_or() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // or(x, false) => x
    let or_x_false = manager.mk_or([x, f]);
    let result = simplifier.simplify(or_x_false, &mut manager);
    assert_eq!(result, x);

    // or(x, true) => true
    let or_x_true = manager.mk_or([x, t]);
    let result = simplifier.simplify(or_x_true, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::True
    ));
}

#[test]
fn test_simplify_implies() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // false => x  =  true
    let imp = manager.mk_implies(f, x);
    let result = simplifier.simplify(imp, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::True
    ));

    // true => x  =  x
    let imp = manager.mk_implies(t, x);
    let result = simplifier.simplify(imp, &mut manager);
    assert_eq!(result, x);
}

#[test]
fn test_simplify_ite() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let y = manager.mk_var("y", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // ite(true, x, y) => x
    let ite = manager.mk_ite(t, x, y);
    let result = simplifier.simplify(ite, &mut manager);
    assert_eq!(result, x);

    // ite(false, x, y) => y
    let ite = manager.mk_ite(f, x, y);
    let result = simplifier.simplify(ite, &mut manager);
    assert_eq!(result, y);

    // ite(cond, x, x) => x
    let ite = manager.mk_ite(x, y, y);
    let result = simplifier.simplify(ite, &mut manager);
    assert_eq!(result, y);
}

#[test]
fn test_simplify_eq() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // x = x  =>  true
    let eq = manager.mk_eq(x, x);
    let result = simplifier.simplify(eq, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::True
    ));

    // true = false  =>  false
    let eq = manager.mk_eq(t, f);
    let result = simplifier.simplify(eq, &mut manager);
    assert!(matches!(
        manager.get(result).expect("key should exist in map").kind,
        TermKind::False
    ));
}

/// Semantic pin: a `not(not(x))` chain of even length simplifies back to
/// the variable, of odd length to its negation.
#[test]
fn simplify_double_negation_pins() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let not_p = manager.mk_not(p);

    let mut even = p;
    for _ in 0..8 {
        even = manager.mk_not(even);
    }
    assert_eq!(simplifier.simplify(even, &mut manager), p);

    let mut odd = p;
    for _ in 0..9 {
        odd = manager.mk_not(odd);
    }
    assert_eq!(simplifier.simplify(odd, &mut manager), not_p);
}

/// Semantic pin: contradiction detection still short-circuits a large
/// conjunction, and flattening still merges nested conjunctions.
#[test]
fn simplify_conjunction_pins() {
    let mut manager = TermManager::new();
    let mut simplifier = Simplifier::new();

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    let not_p = manager.mk_not(p);

    let contradiction = manager.mk_and([p, q, not_p]);
    let simplified = simplifier.simplify(contradiction, &mut manager);
    assert!(matches!(
        manager
            .get(simplified)
            .expect("simplified term exists")
            .kind,
        TermKind::False
    ));

    let inner = manager.mk_and([p, q]);
    let outer = manager.mk_and([inner, q]);
    let flattened = simplifier.simplify(outer, &mut manager);
    let expected = manager.mk_and([p, q]);
    assert_eq!(flattened, expected);
}
