//! `s8_iterative_tests`: tests for `array_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

/// Nesting depth that would overflow the native stack under the previous
/// recursive walk; the assertion is simply that the call **returns**.
///
/// This depth and [`SMALL_STACK`] were scaled down together by a factor
/// of 8 (from 60 000 on 1 MiB).  What the test pins is the ~17 bytes of
/// stack available per level – far under any native frame – not the
/// absolute depth, and the smaller pair costs a fraction of the memory
/// the interner has to keep live.  Never raise one without the other.
const DEEP: usize = 7_500;

/// Worker stack for the deep-nesting test; see [`DEEP`].
const SMALL_STACK: usize = 1 << 17;

#[test]
fn distinct_array_pairs_are_discovered_without_promoting_conditional_separation() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.bool_sort, tm.sorts.bool_sort);
    let a = tm.mk_var("a", sort);
    let b = tm.mk_var("b", sort);
    let c = tm.mk_var("c", sort);
    let distinct = tm.mk_distinct([a, b, c]);
    let p = tm.mk_var("p", tm.sorts.bool_sort);
    let conditional = tm.mk_or([p, distinct]);
    let negative = tm.mk_not(distinct);
    for (root, separated) in [(distinct, 3), (conditional, 0), (negative, 0)] {
        let mut out = ArrayStructure::default();
        collect_array_structure(root, true, &tm, &mut FxHashSet::default(), &mut out);
        assert_eq!(out.eq_pairs.len(), 3);
        assert_eq!(out.input_eq_pairs.len(), 3);
        assert_eq!(out.asserted_diseq_pairs.len(), separated);
    }
}

/// Build `store(store(...store(a, i, v)..., i, v), i, v)`, `depth` levels.
fn deep_store_chain(tm: &mut TermManager, depth: usize) -> (TermId, TermId) {
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let base = tm.mk_var("a", array_sort);
    let idx = tm.mk_int(num_bigint::BigInt::from(1));
    let val = tm.mk_int(num_bigint::BigInt::from(7));
    let mut current = base;
    for _ in 0..depth {
        current = tm.mk_store(current, idx, val);
    }
    (current, idx)
}

#[test]
fn s8_collect_array_structure_deep_store_chain_returns() {
    // A 128 KiB stack: the recursive version could not survive `DEEP`
    // frames, so returning at all is the proof of the conversion.
    let handle = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let mut tm = TermManager::new();
            let (deep, idx) = deep_store_chain(&mut tm, DEEP);
            let select = tm.mk_select(deep, idx);
            let mut visited = FxHashSet::default();
            let mut out = ArrayStructure::default();
            collect_array_structure(select, true, &tm, &mut visited, &mut out);
            out.selects.len()
        })
        .expect("spawn deep-nesting worker");
    assert_eq!(handle.join().ok(), Some(1));
}

/// A doubling DAG: without the `visited` set this would expand
/// exponentially instead of completing immediately.
#[test]
fn s8_collect_array_structure_shared_dag_completes() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let mut current = tm.mk_var("x", int_sort);
    for _ in 0..55 {
        current = tm.mk_add(vec![current, current]);
    }
    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    collect_array_structure(current, true, &tm, &mut visited, &mut out);
    assert!(out.selects.is_empty());
}

/// Semantic pin: the walk still records selects, read indices, array
/// equalities and `var = store(..)` aliases, in the recursive order.
#[test]
fn s8_collect_array_structure_records_same_structure() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("a", array_sort);
    let b = tm.mk_var("b", array_sort);
    let i = tm.mk_int(num_bigint::BigInt::from(1));
    let j = tm.mk_int(num_bigint::BigInt::from(2));
    let v = tm.mk_int(num_bigint::BigInt::from(9));
    let store_a = tm.mk_store(a, i, v);
    let alias = tm.mk_eq(b, store_a);
    let sel_i = tm.mk_select(a, i);
    let sel_j = tm.mk_select(a, j);
    let sel_eq = tm.mk_eq(sel_i, sel_j);
    let both = tm.mk_and(vec![alias, sel_eq]);

    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    collect_array_structure(both, true, &tm, &mut visited, &mut out);

    // `b = store(a, i, v)` is recorded as an alias and as an array-sorted
    // equality pair; the two selects are recorded left to right.
    assert_eq!(out.aliases.get(&b), Some(&vec![store_a]));
    assert_eq!(out.eq_pairs, vec![(b, store_a)]);
    assert_eq!(
        out.selects,
        vec![(sel_i, a, i), (sel_j, a, j)],
        "select order must match the recursive pre-order"
    );
    assert_eq!(out.read_indices.get(&a), Some(&vec![i, j]));
    // The alias equality is a positive conjunct of the walked root, so it
    // is recorded as an input pair AND as a level-0 (asserted) alias; the
    // `select` equality is Int-sorted, so no pair is recorded for it.
    assert!(out.input_eq_pairs.contains(&(b, store_a)));
    assert!(out.asserted_aliases.contains(&(b, store_a)));
    assert!(out.asserted_diseq_pairs.is_empty());
}

/// The asserted-context/polarity bookkeeping: only a `not(= a b)` that is
/// a conjunct of the walked root counts as an asserted array
/// disequality; the same shape under an `or` is conditional and must not
/// be recorded (it would mint an unconditional extensionality witness).
#[test]
fn s8_collect_array_structure_asserted_diseq_context() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("a", array_sort);
    let b = tm.mk_var("b", array_sort);
    let t = tm.mk_var("t", tm.sorts.bool_sort);
    let eq_ab = tm.mk_eq(a, b);
    let diseq = tm.mk_not(eq_ab);

    // Conjunct of the root: an asserted disequality.
    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    let root = tm.mk_and(vec![diseq, t]);
    collect_array_structure(root, true, &tm, &mut visited, &mut out);
    assert_eq!(
        out.asserted_diseq_pairs,
        FxHashSet::from_iter([(unordered_pair(a, b))])
    );

    // Under an `or`: conditional, not asserted.
    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    let root = tm.mk_or(vec![diseq, t]);
    collect_array_structure(root, true, &tm, &mut visited, &mut out);
    assert!(out.asserted_diseq_pairs.is_empty());
    // ... but it is still an `eq_pair` (valid congruence material).
    assert_eq!(out.eq_pairs, vec![(a, b)]);
}

#[test]
fn conditional_instance_root_does_not_assert_an_array_disequality() {
    let mut manager = TermManager::new();
    let int = manager.sorts.int_sort;
    let array = manager.sorts.array(int, int);
    let a = manager.mk_var("a", array);
    let b = manager.mk_var("b", array);
    let eq = manager.mk_eq(a, b);
    let diseq = manager.mk_not(eq);
    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    collect_array_structure_with_asserted(diseq, false, false, &manager, &mut visited, &mut out);
    assert!(out.asserted_diseq_pairs.is_empty());
    assert_eq!(out.eq_pairs, [(a, b)]);
}

/// Cross-theory arguments are interface arrays; plain `select` array
/// operands are not (their arrangement is witnessed by the reads
/// themselves), and neither are array `ite` operands (see the walk's
/// `Ite` arm for why).
#[test]
fn s8_collect_array_structure_interface_arrays() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("a", array_sort);
    let b = tm.mk_var("b", array_sort);
    let i = tm.mk_int(num_bigint::BigInt::from(1));

    // g(a) with g uninterpreted: `a` is an interface array.
    let ga = tm.mk_apply("g", vec![a], array_sort);
    let _ = tm.mk_eq(ga, b);
    let sel = tm.mk_select(a, i);
    let _ = tm.mk_eq(sel, i);

    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    collect_array_structure(sel, true, &tm, &mut visited, &mut out);
    assert!(
        out.interface_arrays.is_empty(),
        "a select's array operand is not an interface array"
    );

    let mut visited = FxHashSet::default();
    let mut out = ArrayStructure::default();
    collect_array_structure(ga, true, &tm, &mut visited, &mut out);
    assert_eq!(out.interface_arrays, vec![a]);
}
