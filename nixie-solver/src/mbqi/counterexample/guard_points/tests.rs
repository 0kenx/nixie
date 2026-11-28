//! `tests`: tests for `guard_points`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn tracked(manager: &mut TermManager, vars: &[(&str, SortId)], body: TermId) -> QuantifiedFormula {
    let term = manager.mk_forall(vars.iter().copied(), body);
    let names = vars
        .iter()
        .map(|&(name, sort)| (manager.intern_str(name), sort))
        .collect();
    QuantifiedFormula::new(term, names, body, true)
}

#[test]
fn integer_guard_finds_a_point_absent_from_the_model() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let x = m.mk_var("x", int);
    let seven = m.mk_int(7);
    let zero = m.mk_int(0);
    let body = m.mk_le(x, seven);
    let q = tracked(&mut m, &[("x", int)], body);
    let mut generator = CounterExampleGenerator::new();
    let found =
        generator.guard_point_counterexamples(&q, &[vec![zero]], &CompletedModel::new(), &mut m);
    assert_eq!(found.len(), 1);
    assert_eq!(
        literal_value(found[0].witnesses[0], &m),
        Some(BigInt::from(8))
    );
    assert!(generator.exhaustive_candidates.is_empty());
    assert!(generator.candidate_cache.is_empty());
}

#[test]
fn wide_bv_neighbours_wrap_exactly_and_refute_signed_guard() {
    let mut m = TermManager::new();
    let sort = m.sorts.bitvec(129);
    let x = m.mk_var("x", sort);
    let zero = m.mk_bitvec(0, 129);
    let maximum: BigInt = (BigInt::from(1u8) << 129u32) - 1u8;
    let points = neighbourhood(zero, &mut m);
    assert!(
        points
            .iter()
            .any(|&p| literal_value(p, &m) == Some(maximum.clone()))
    );
    let body = m.mk_bv_sle(zero, x);
    let q = tracked(&mut m, &[("x", sort)], body);
    let mut generator = CounterExampleGenerator::new();
    let found =
        generator.guard_point_counterexamples(&q, &[vec![zero]], &CompletedModel::new(), &mut m);
    assert_eq!(found.len(), 1);
    assert_eq!(literal_value(found[0].witnesses[0], &m), Some(maximum));
}

#[test]
fn nested_binders_do_not_contribute_shadowed_boundaries() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let x = m.mk_var("x", int);
    let n = m.mk_int(99);
    let body = m.mk_lt(x, n);
    let inner = m.mk_forall([("x", int)], body);
    let name = m.intern_str("x");
    let mut work = MAX_GUARD_WORK;
    assert!(guard_points(inner, name, int, &mut m, &mut work).is_empty());
}

#[test]
fn array_write_indices_supply_guard_points() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let sort = m.sorts.array(int, int);
    let a = m.mk_var("a", sort);
    let x = m.mk_var("x", int);
    let n = m.mk_int(57);
    let one = m.mk_int(1);
    let store = m.mk_store(a, n, one);
    let read = m.mk_select(store, x);
    let name = m.intern_str("x");
    let mut work = MAX_GUARD_WORK;
    let points = guard_points(read, name, int, &mut m, &mut work);
    assert_eq!(
        points
            .iter()
            .filter_map(|&p| literal_value(p, &m))
            .collect::<Vec<_>>(),
        vec![56.into(), 57.into(), 58.into()]
    );
}

#[test]
fn many_old_axes_cannot_hide_a_new_point_behind_an_exponential_prefix() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let names: Vec<_> = (0..24).map(|i| format!("x{i}")).collect();
    let vars: Vec<_> = names.iter().map(|s| (s.as_str(), int)).collect();
    let x = m.mk_var("x23", int);
    let n = m.mk_int(100);
    let body = m.mk_le(x, n);
    let q = tracked(&mut m, &vars, body);
    let candidates = vec![(0..10).map(|i| m.mk_int(i)).collect::<Vec<_>>(); 24];
    let mut generator = CounterExampleGenerator::new();
    let found =
        generator.guard_point_counterexamples(&q, &candidates, &CompletedModel::new(), &mut m);
    assert!(!found.is_empty());
    assert!(generator.stats.num_combinations_tried <= MAX_GUARD_COMBINATIONS);
    assert!(
        found
            .iter()
            .all(|c| literal_value(c.witnesses[23], &m) == Some(101.into()))
    );
}
