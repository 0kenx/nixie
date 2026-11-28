//! `tests`: tests for `rewriting`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_double_negation() {
    let mut manager = TermManager::new();
    let rule = DoubleNegationRule;

    // Create ¬¬p where p is a variable
    // (can't use boolean constants as mk_not simplifies them)
    let p = manager.mk_var("p", manager.sorts.bool_sort);

    // Manually construct ¬¬p to test the rule
    let not_p_kind = TermKind::Not(p);
    let not_p = manager.intern(not_p_kind, manager.sorts.bool_sort);
    let not_not_p_kind = TermKind::Not(not_p);
    let not_not_p = manager.intern(not_not_p_kind, manager.sorts.bool_sort);

    let result = rule.apply(not_not_p, &mut manager);
    assert_eq!(result, Some(p));
}

#[test]
fn test_de_morgan_and() {
    let mut manager = TermManager::new();
    let rule = DeMorganRule;

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    let and = manager.mk_and([p, q]);
    let not_and = manager.mk_not(and);

    // ¬(p ∧ q) → ¬p ∨ ¬q
    if let Some(result) = rule.apply(not_and, &mut manager) {
        if let Some(result_term) = manager.get(result) {
            assert!(matches!(result_term.kind, TermKind::Or(_)));
        }
    } else {
        panic!("De Morgan's law should apply");
    }
}

#[test]
fn test_implication_elimination() {
    let mut manager = TermManager::new();
    let rule = ImplicationEliminationRule;

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    let implies = manager.mk_implies(p, q);

    // p → q becomes ¬p ∨ q
    if let Some(result) = rule.apply(implies, &mut manager) {
        if let Some(result_term) = manager.get(result) {
            assert!(matches!(result_term.kind, TermKind::Or(_)));
        }
    } else {
        panic!("Implication elimination should apply");
    }
}

#[test]
fn test_arithmetic_identity() {
    let mut manager = TermManager::new();
    let rule = ArithmeticIdentityRule;
    let x = manager.mk_var("x", manager.sorts.int_sort);

    // The builder itself now applies these identities at construction
    // time (Z3's rewriter layering): `mk_add([x, 0])` IS `x`, and
    // `mk_mul([x, 1])` IS `x`, so the rule has nothing to do on a
    // builder-built term.  The rule remains for terms constructed by
    // other paths; what this test pins is the *outcome* the layering
    // must produce either way.
    let zero = manager.mk_int(0);
    let sum = manager.mk_add([x, zero]);
    assert_eq!(sum, x, "x + 0 must already be x at construction");
    assert_eq!(rule.apply(sum, &mut manager), None);

    let one = manager.mk_int(1);
    let product = manager.mk_mul([x, one]);
    assert_eq!(product, x, "x * 1 must already be x at construction");
    assert_eq!(rule.apply(product, &mut manager), None);
}

#[test]
fn test_constant_folding() {
    let mut manager = TermManager::new();
    let rule = ArithmeticConstantFoldingRule;

    // (+ 1 2 3) folds AT CONSTRUCTION now (the builder folds numeral
    // arguments exactly, in `BigInt` -- see `manager/builder.rs`), so
    // `sum` is already `IntConst(6)` and the rule is a no-op on it.
    // The rule itself is still exercised by terms that reach it
    // unfolded; what this test pins is that the numeral chain never
    // survives construction with the wrong value.
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let sum = manager.mk_add([one, two, three]);

    match &manager.get(sum).map(|t| t.kind.clone()) {
        Some(TermKind::IntConst(n)) => {
            assert_eq!(*n, num_bigint::BigInt::from(6));
        }
        _ => panic!("(+ 1 2 3) must fold to IntConst(6) at construction"),
    }
    assert_eq!(rule.apply(sum, &mut manager), None);
}

#[test]
fn test_ite_simplification() {
    let mut manager = TermManager::new();
    let rule = IteSimplificationRule;

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let q = manager.mk_var("q", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // ITE(true, p, q) → p
    let ite_kind = TermKind::Ite(t, p, q);
    let ite = manager.intern(ite_kind, manager.sorts.bool_sort);
    let result = rule.apply(ite, &mut manager);
    assert_eq!(result, Some(p));

    // ITE(c, t, t) → t
    let ite_kind = TermKind::Ite(p, t, t);
    let ite = manager.intern(ite_kind, manager.sorts.bool_sort);
    let result = rule.apply(ite, &mut manager);
    assert_eq!(result, Some(t));

    // ITE(c, true, false) → c
    let ite_kind = TermKind::Ite(p, t, f);
    let ite = manager.intern(ite_kind, manager.sorts.bool_sort);
    let result = rule.apply(ite, &mut manager);
    assert_eq!(result, Some(p));
}

#[test]
fn test_standard_rules() {
    let mut manager = TermManager::new();
    let rules = standard_rules();

    // Test that standard rules work
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let not_p = manager.mk_not(p);
    let not_not_p = manager.mk_not(not_p);

    let result = rules.apply_fixpoint(not_not_p, &mut manager);
    assert_eq!(result, p);
}

#[test]
fn test_equality_simplification() {
    let mut manager = TermManager::new();
    let rule = EqualitySimplificationRule;

    let x = manager.mk_var("x", manager.sorts.int_sort);

    // x = x → true (use intern to bypass mk_eq simplifications)
    let eq = manager.intern(TermKind::Eq(x, x), manager.sorts.bool_sort);
    let result = rule.apply(eq, &mut manager);
    assert_eq!(result, Some(manager.mk_true()));

    // x < x → false
    let lt = manager.intern(TermKind::Lt(x, x), manager.sorts.bool_sort);
    let result = rule.apply(lt, &mut manager);
    assert_eq!(result, Some(manager.mk_false()));

    // x ≤ x → true
    let le = manager.intern(TermKind::Le(x, x), manager.sorts.bool_sort);
    let result = rule.apply(le, &mut manager);
    assert_eq!(result, Some(manager.mk_true()));
}

#[test]
fn test_comparison_normalization() {
    let mut manager = TermManager::new();
    let rule = ComparisonNormalizationRule;

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    // x > y → y < x
    let gt = manager.mk_gt(x, y);
    let result = rule.apply(gt, &mut manager);
    if let Some(normalized) = result
        && let Some(term) = manager.get(normalized)
    {
        assert!(matches!(term.kind, TermKind::Lt(..)));
    }

    // x ≥ y → y ≤ x
    let ge = manager.mk_ge(x, y);
    let result = rule.apply(ge, &mut manager);
    if let Some(normalized) = result
        && let Some(term) = manager.get(normalized)
    {
        assert!(matches!(term.kind, TermKind::Le(..)));
    }
}

#[test]
fn test_distributivity() {
    let mut manager = TermManager::new();
    let rule = DistributivityRule;

    let a = manager.mk_var("a", manager.sorts.int_sort);
    let b = manager.mk_var("b", manager.sorts.int_sort);
    let c = manager.mk_var("c", manager.sorts.int_sort);

    // a * (b + c) → a*b + a*c
    let sum = manager.mk_add([b, c]);
    let mul = manager.mk_mul([a, sum]);

    let result = rule.apply(mul, &mut manager);
    assert!(result.is_some());

    if let Some(distributed) = result
        && let Some(term) = manager.get(distributed)
    {
        assert!(matches!(term.kind, TermKind::Add(_)));
    }
}

#[test]
fn test_boolean_propagation() {
    let mut manager = TermManager::new();
    let rule = BooleanPropagationRule;

    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let f = manager.mk_false();

    // true ∧ p → p (use intern to bypass mk_and simplifications)
    let and_true = manager.intern(
        TermKind::And(smallvec::smallvec![t, p]),
        manager.sorts.bool_sort,
    );
    let result = rule.apply(and_true, &mut manager);
    assert_eq!(result, Some(p));

    // false ∧ p → false
    let and_false = manager.intern(
        TermKind::And(smallvec::smallvec![f, p]),
        manager.sorts.bool_sort,
    );
    let result = rule.apply(and_false, &mut manager);
    assert_eq!(result, Some(f));

    // true ∨ p → true
    let or_true = manager.intern(
        TermKind::Or(smallvec::smallvec![t, p]),
        manager.sorts.bool_sort,
    );
    let result = rule.apply(or_true, &mut manager);
    assert_eq!(result, Some(t));

    // false ∨ p → p
    let or_false = manager.intern(
        TermKind::Or(smallvec::smallvec![f, p]),
        manager.sorts.bool_sort,
    );
    let result = rule.apply(or_false, &mut manager);
    assert_eq!(result, Some(p));
}
