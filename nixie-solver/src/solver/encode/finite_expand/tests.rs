//! `tests`: tests for `finite_expand`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

/// `∀i. (0 ≤ i ∧ i ≤ 2) ⇒ p(i)` expands to the three-way conjunction.
#[test]
fn forall_literal_box_expands_to_conjunction() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let index = manager.mk_var("i", int_sort);
    let zero = manager.mk_int(0);
    let two = manager.mk_int(2);
    let lower = manager.mk_ge(index, zero);
    let upper = manager.mk_le(index, two);
    let guard = manager.mk_and([lower, upper]);
    let predicate = manager.mk_apply("p", [index], bool_sort);
    let body = manager.mk_implies(guard, predicate);
    let quantifier = manager.mk_forall([("i", int_sort)], body);

    let entailed = FxHashMap::default();
    let expanded = expand_finite_quantifiers(quantifier, &mut manager, 64, &entailed)
        .expect("bounded box must expand");

    match manager.get(expanded).map(|t| t.kind.clone()) {
        Some(TermKind::And(args)) => assert_eq!(args.len(), 3),
        other => panic!("expected a 3-way conjunction, got {other:?}"),
    }
    assert!(!contains_quantifier(expanded, &manager));
}

/// `∃i. (0 ≤ i ∧ i ≤ 3 ∧ p(i))` expands to the four-way disjunction that
/// lets the ground solver pick the witness.
#[test]
fn exists_literal_box_expands_to_disjunction() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let index = manager.mk_var("i", int_sort);
    let zero = manager.mk_int(0);
    let three = manager.mk_int(3);
    let lower = manager.mk_ge(index, zero);
    let upper = manager.mk_le(index, three);
    let predicate = manager.mk_apply("p", [index], bool_sort);
    let body = manager.mk_and([lower, upper, predicate]);
    let quantifier = manager.mk_exists([("i", int_sort)], body);

    let entailed = FxHashMap::default();
    let expanded = expand_finite_quantifiers(quantifier, &mut manager, 64, &entailed)
        .expect("bounded box must expand");

    match manager.get(expanded).map(|t| t.kind.clone()) {
        Some(TermKind::Or(args)) => assert_eq!(args.len(), 4),
        other => panic!("expected a 4-way disjunction, got {other:?}"),
    }
}

/// An empty interval is still an exact rewrite: `∀` is vacuously true and
/// `∃` has no witness at all.
#[test]
fn empty_interval_collapses_to_a_constant() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let index = manager.mk_var("i", int_sort);
    let five = manager.mk_int(5);
    let two = manager.mk_int(2);
    let lower = manager.mk_ge(index, five);
    let upper = manager.mk_le(index, two);
    let predicate = manager.mk_apply("p", [index], bool_sort);

    let guard = manager.mk_and([lower, upper]);
    let forall_body = manager.mk_implies(guard, predicate);
    let forall = manager.mk_forall([("i", int_sort)], forall_body);
    let expanded_forall =
        expand_finite_quantifiers(forall, &mut manager, 64, &FxHashMap::default())
            .expect("empty box must expand");
    assert!(matches!(
        manager.get(expanded_forall).map(|t| t.kind.clone()),
        Some(TermKind::True)
    ));

    let exists_body = manager.mk_and([lower, upper, predicate]);
    let exists = manager.mk_exists([("i", int_sort)], exists_body);
    let expanded_exists =
        expand_finite_quantifiers(exists, &mut manager, 64, &FxHashMap::default())
            .expect("empty box must expand");
    assert!(matches!(
        manager.get(expanded_exists).map(|t| t.kind.clone()),
        Some(TermKind::False)
    ));
}

/// A box wider than the budget is declined outright, so the quantifier
/// keeps its ordinary MBQI path.
#[test]
fn over_budget_box_is_declined() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let index = manager.mk_var("i", int_sort);
    let zero = manager.mk_int(0);
    let hundred = manager.mk_int(100);
    let lower = manager.mk_ge(index, zero);
    let upper = manager.mk_le(index, hundred);
    let guard = manager.mk_and([lower, upper]);
    let predicate = manager.mk_apply("p", [index], bool_sort);
    let body = manager.mk_implies(guard, predicate);
    let quantifier = manager.mk_forall([("i", int_sort)], body);

    assert!(
        expand_finite_quantifiers(quantifier, &mut manager, 64, &FxHashMap::default()).is_none(),
        "a 101-point box must not be expanded under a budget of 64"
    );
}

/// A symbolic bound is only concrete once the caller supplies the value the
/// assertion set entails for it; without that entry the quantifier falls
/// through unchanged.
#[test]
fn symbolic_bound_needs_an_entailed_value() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let index = manager.mk_var("i", int_sort);
    let limit = manager.mk_var("n", int_sort);
    let zero = manager.mk_int(0);
    let lower = manager.mk_ge(index, zero);
    let upper = manager.mk_lt(index, limit);
    let guard = manager.mk_and([lower, upper]);
    let predicate = manager.mk_apply("p", [index], bool_sort);
    let body = manager.mk_implies(guard, predicate);
    let quantifier = manager.mk_forall([("i", int_sort)], body);

    assert!(
        expand_finite_quantifiers(quantifier, &mut manager, 64, &FxHashMap::default()).is_none(),
        "an unpinned `n` is not a concrete bound"
    );

    let mut entailed: FxHashMap<TermId, BigInt> = FxHashMap::default();
    entailed.insert(limit, BigInt::from(4));
    let expanded = expand_finite_quantifiers(quantifier, &mut manager, 64, &entailed)
        .expect("`n = 4` makes `i < n` the interval [0, 3]");
    match manager.get(expanded).map(|t| t.kind.clone()) {
        Some(TermKind::And(args)) => assert_eq!(args.len(), 4),
        other => panic!("expected a 4-way conjunction, got {other:?}"),
    }
}

/// An inner quantifier that reads an enclosing bound variable must not be
/// spliced in place: `substitute` would alpha-rename the enclosing binder
/// and detach the body from it.  It becomes eligible only after the outer
/// quantifier has been expanded into ground instances.
#[test]
fn inner_quantifier_over_outer_variable_waits_for_the_outer_expansion() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let outer = manager.mk_var("x", int_sort);
    let inner = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let one = manager.mk_int(1);

    let inner_lower = manager.mk_ge(inner, zero);
    let inner_upper = manager.mk_le(inner, one);
    let related = manager.mk_apply("q", [outer, inner], bool_sort);
    let inner_body = manager.mk_and([inner_lower, inner_upper, related]);
    let exists = manager.mk_exists([("y", int_sort)], inner_body);

    // On its own the inner existential mentions the *free* `x`, but nothing
    // binds `x` in that term, so it is expandable.
    assert!(expand_finite_quantifiers(exists, &mut manager, 64, &FxHashMap::default()).is_some());

    let outer_lower = manager.mk_ge(outer, zero);
    let outer_upper = manager.mk_le(outer, one);
    let outer_guard = manager.mk_and([outer_lower, outer_upper]);
    let outer_body = manager.mk_implies(outer_guard, exists);
    let forall = manager.mk_forall([("x", int_sort)], outer_body);

    let expanded = expand_finite_quantifiers(forall, &mut manager, 64, &FxHashMap::default())
        .expect("the outer box expands, and the inner one follows it");
    assert!(
        !contains_quantifier(expanded, &manager),
        "both levels must be ground after the sweeps"
    );
    // `x` was replaced by literals, so no free `x` may survive.
    let free = collect_free_vars_including_patterns(expanded, &manager);
    assert!(
        !free.contains(&outer),
        "the outer bound variable must not leak out as a free constant"
    );
}
