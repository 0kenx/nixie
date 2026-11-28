//! `tests`: tests for `select_store_elim`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_select_store_elim_tactic() {
    let tactic = SelectStoreElimTactic::new();
    assert_eq!(tactic.stats.select_store_same_index, 0);
}

#[test]
fn test_store_chain_analysis() {
    let _tactic = SelectStoreElimTactic::new();
    let chain = StoreChain {
        base: TermId::from(0),
        stores: vec![(TermId::from(1), TermId::from(2))],
    };
    assert_eq!(chain.stores.len(), 1);
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so a recursive walk over a deep term would abort instead of getting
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

#[test]
fn test_rewrite_and_chain_building_handle_deeply_nested_terms() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut tm = TermManager::new();
        let bool_sort = tm.sorts.bool_sort;
        let int_sort = tm.sorts.int_sort;
        let x = tm.mk_var("x", int_sort);
        let zero = tm.mk_int(0);

        // A 50k-deep negation chain. `intern_term` bypasses `mk_not`'s
        // double-negation folding so the depth is real.
        let base = tm.mk_le(zero, x);
        let mut current = base;
        for _ in 0..DEPTH {
            current = tm.intern_term(TermKind::Not(current), bool_sort);
        }

        let mut tactic = SelectStoreElimTactic::new();
        let rewritten = tactic
            .apply(current, &mut tm)
            .expect("deep rewrite should succeed");

        // The rebuild goes through `mk_not`, which folds double negations,
        // so the chain collapses back to the base comparison (DEPTH is
        // even). The point of the test is that neither phase recursed.
        assert_eq!(rewritten, base);
    });
}

/// Reference implementation of the original eager chain-building phase:
/// every reachable store node gets its own fully materialized
/// [`StoreChain`]. Used to pin the lazy path's chains against the old
/// path's, which is the only thing extensionality ever observed.
fn eager_store_chains(
    tactic: &SelectStoreElimTactic,
    tid: TermId,
    tm: &TermManager,
) -> FxHashMap<TermId, StoreChain> {
    let mut chains = FxHashMap::default();
    let mut stack = vec![tid];
    let mut visited: FxHashSet<TermId> = FxHashSet::default();

    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        let Some(term) = tm.get(current) else {
            continue;
        };
        if let TermKind::Store(_, _, _) = &term.kind {
            let chain = SelectStoreElimTactic::analyze_store_chain(current, tm)
                .expect("chain analysis should succeed");
            chains.insert(current, chain);
        }
        stack.extend(tactic.get_children(&term.kind));
    }

    chains
}

/// A formula with nested stores, aliasing and non-aliasing constant
/// indices, a variable index, selects, and a boolean skeleton.
fn nontrivial_nest(tm: &mut TermManager) -> TermId {
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("a", array_sort);
    let i = tm.mk_var("i", int_sort);
    let one = tm.mk_int(1);
    let two = tm.mk_int(2);
    let ten = tm.mk_int(10);
    let twenty = tm.mk_int(20);

    let s1 = tm.mk_store(a, one, ten);
    let s2 = tm.mk_store(s1, two, twenty);
    let s3 = tm.mk_store(s2, i, ten);

    // Same base, same index→value map, opposite nesting order.
    let permuted_inner = tm.mk_store(a, two, twenty);
    let permuted = tm.mk_store(permuted_inner, one, ten);
    let ext = tm.mk_eq(s2, permuted);

    let sel_same = tm.mk_select(s2, two);
    let sel_diff = tm.mk_select(s2, one);
    let sel_unknown = tm.mk_select(s3, one);

    let eq1 = tm.mk_eq(sel_same, twenty);
    let eq2 = tm.mk_eq(sel_diff, ten);
    let eq3 = tm.mk_eq(sel_unknown, ten);
    let inner = tm.mk_or(vec![eq2, eq3]);
    let negated = tm.mk_not(inner);
    tm.mk_and(vec![eq1, negated, ext])
}

#[test]
fn test_lazy_chains_match_the_eager_chains_on_a_nontrivial_nest() {
    let mut tm = TermManager::new();
    let formula = nontrivial_nest(&mut tm);

    let mut tactic = SelectStoreElimTactic::new();
    let expected = eager_store_chains(&tactic, formula, &tm);
    assert!(
        expected.len() >= 5,
        "the pinned nest must contain several store nodes"
    );

    tactic
        .collect_store_terms(formula, &tm)
        .expect("scan should succeed");

    // Same set of store terms...
    let mut recorded: Vec<TermId> = tactic.store_terms.iter().copied().collect();
    let mut eager: Vec<TermId> = expected.keys().copied().collect();
    recorded.sort();
    eager.sort();
    assert_eq!(recorded, eager);

    // ...and, for each of them, the very same chain.
    for (tid, chain) in &expected {
        let lazy = tactic
            .store_chain(*tid, &tm)
            .expect("chain analysis should succeed")
            .expect("a recorded store term must have a chain");
        assert_eq!(lazy.base, chain.base);
        assert_eq!(lazy.stores, chain.stores);
    }

    // Non-store terms still have no chain, as before.
    let non_store = tm.mk_int(1);
    assert!(
        tactic
            .store_chain(non_store, &tm)
            .expect("lookup should succeed")
            .is_none()
    );
}

#[test]
fn test_extensionality_output_is_pinned() {
    // Permuted stores over disjoint constant indices on a shared base:
    // the two arrays are equal, and the tactic must say so.
    let mut tm = TermManager::new();
    let formula = nontrivial_nest(&mut tm);

    let mut tactic = SelectStoreElimTactic::new();
    let rewritten = tactic.apply(formula, &mut tm).expect("rewrite succeeds");

    let expected = {
        let int_sort = tm.sorts.int_sort;
        let array_sort = tm.sorts.array(int_sort, int_sort);
        let a = tm.mk_var("a", array_sort);
        let i = tm.mk_var("i", int_sort);
        let one = tm.mk_int(1);
        let two = tm.mk_int(2);
        let ten = tm.mk_int(10);
        let twenty = tm.mk_int(20);
        let s1 = tm.mk_store(a, one, ten);
        let s2 = tm.mk_store(s1, two, twenty);
        let s3 = tm.mk_store(s2, i, ten);

        // select(store(_, 2, 20), 2) → 20.
        let eq1 = tm.mk_eq(twenty, twenty);
        // select(store(_, 2, 20), 1) → select(store(a, 1, 10), 1): the
        // pass peels exactly one level, it does not re-simplify.
        let sel_peeled = tm.mk_select(s1, one);
        let eq2 = tm.mk_eq(sel_peeled, ten);
        // select(store(_, i, 10), 1) is untouched: `i` may alias 1.
        let sel_unknown = tm.mk_select(s3, one);
        let eq3 = tm.mk_eq(sel_unknown, ten);
        let inner = tm.mk_or(vec![eq2, eq3]);
        let negated = tm.mk_not(inner);
        // The permuted stores are provably the same array.
        let ext = tm.mk_true();
        tm.mk_and(vec![eq1, negated, ext])
    };
    assert_eq!(rewritten, expected);
    assert_eq!(tactic.stats().extensionality_apps, 1);
    assert_eq!(tactic.stats().select_store_same_index, 1);
    assert_eq!(tactic.stats().select_store_diff_index, 1);
}

#[test]
fn test_extensionality_does_not_fire_on_different_bases() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("a", array_sort);
    let b = tm.mk_var("b", array_sort);
    let one = tm.mk_int(1);
    let ten = tm.mk_int(10);
    let lhs = tm.mk_store(a, one, ten);
    let rhs = tm.mk_store(b, one, ten);
    let formula = tm.mk_eq(lhs, rhs);

    let mut tactic = SelectStoreElimTactic::new();
    let rewritten = tactic.apply(formula, &mut tm).expect("rewrite succeeds");
    assert_eq!(rewritten, formula);
    assert_eq!(tactic.stats().extensionality_apps, 0);
}

#[test]
fn test_deep_store_chain_is_walked_iteratively() {
    run_with_small_stack(|| {
        // 50k stores: with chains materialized per store node this was
        // quadratic and had to be capped at 1k. Chains are now built only
        // when extensionality asks for one, so both phases are linear.
        const CHAIN: usize = 50_000;

        let mut tm = TermManager::new();
        let int_sort = tm.sorts.int_sort;
        let array_sort = tm.sorts.array(int_sort, int_sort);
        let base = tm.mk_var("a", array_sort);

        let mut array = base;
        for i in 0..CHAIN {
            let index = tm.mk_int(i as i64);
            let value = tm.mk_int((i * 2) as i64);
            array = tm.mk_store(array, index, value);
        }

        let probe = tm.mk_int(0);
        let selected = tm.mk_select(array, probe);

        let mut tactic = SelectStoreElimTactic::new();
        let rewritten = tactic
            .apply(selected, &mut tm)
            .expect("deep store-chain rewrite should succeed");

        // The outermost store has a provably distinct constant index, so
        // one level is peeled off (this pass peels a single level).
        assert_ne!(rewritten, selected);
        assert_eq!(tactic.stats().select_store_diff_index, 1);
    });
}

#[test]
fn test_select_over_store_same_index_yields_value() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let base = tm.mk_var("a", array_sort);
    let index = tm.mk_var("i", int_sort);
    let value = tm.mk_int(42);

    let stored = tm.mk_store(base, index, value);
    let selected = tm.mk_select(stored, index);

    let mut tactic = SelectStoreElimTactic::new();
    let rewritten = tactic.apply(selected, &mut tm).expect("rewrite succeeds");
    assert_eq!(rewritten, value);
    assert_eq!(tactic.stats().select_store_same_index, 1);
}

#[test]
fn test_select_over_unknown_index_is_not_peeled() {
    // select(store(a, i, v), j) with i, j unrelated variables must keep
    // the store: the indices may alias.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let base = tm.mk_var("a", array_sort);
    let i = tm.mk_var("i", int_sort);
    let j = tm.mk_var("j", int_sort);
    let value = tm.mk_int(42);

    let stored = tm.mk_store(base, i, value);
    let selected = tm.mk_select(stored, j);

    let mut tactic = SelectStoreElimTactic::new();
    let rewritten = tactic.apply(selected, &mut tm).expect("rewrite succeeds");
    assert_eq!(rewritten, selected);
    assert_eq!(tactic.stats().select_store_same_index, 0);
    assert_eq!(tactic.stats().select_store_diff_index, 0);
}

#[test]
fn test_stats() {
    let mut tactic = SelectStoreElimTactic::new();
    tactic.stats.select_store_same_index = 5;
    tactic.stats.redundant_store_elim = 3;

    assert_eq!(tactic.stats().select_store_same_index, 5);
    assert_eq!(tactic.stats().redundant_store_elim, 3);
}
