//! `tests`: tests for `store_pairs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The all-pairs loop this module replaced, as the oracle: every pair of
/// stores visited, each tested for a shared base or an explicit equality.
/// Its candidate list is the sequence the indexed walk must reproduce.
fn filtered_store_congruence(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
    numeric_premise_pairs: &mut Vec<(TermId, TermId)>,
) {
    let mut apps = collected.store_apps.clone();
    apps.sort_unstable_by_key(|t| t.raw());
    apps.dedup();
    let input_pairs: FxHashSet<(TermId, TermId)> = collected
        .eq_pairs
        .iter()
        .map(|(a, b)| if a < b { (*a, *b) } else { (*b, *a) })
        .collect();
    let mut pairs = 0usize;
    for w in 0..apps.len() {
        for v in (w + 1)..apps.len() {
            if pairs >= MAX_STORE_PAIRS {
                return;
            }
            let (s1, s2) = (apps[w], apps[v]);
            let same_base = |x: TermId, y: TermId| match (
                manager.get(x).map(|n| n.kind.clone()),
                manager.get(y).map(|n| n.kind.clone()),
            ) {
                (Some(TermKind::Store(bx, _, _)), Some(TermKind::Store(by, _, _))) => bx == by,
                _ => false,
            };
            let key = if s1 < s2 { (s1, s2) } else { (s2, s1) };
            if !same_base(s1, s2) && !input_pairs.contains(&key) {
                continue;
            }
            pairs += 1;
            instance(manager, s1, s2, candidates, numeric_premise_pairs);
        }
    }
}

/// One enumeration's output: the candidate lemmas, then the numeric premise pairs.
type Family = (Vec<TermId>, Vec<(TermId, TermId)>);

/// Both enumerations over `roots`: the oracle's and the indexed walk's.
fn both(roots: &[TermId], manager: &mut TermManager) -> (Family, Family) {
    let mut structure = ArrayStructure::default();
    let mut visited = FxHashSet::default();
    for &root in roots {
        super::super::collect_array_structure(root, true, manager, &mut visited, &mut structure);
    }
    let (mut expected, mut expected_premises) = (Vec::new(), Vec::new());
    filtered_store_congruence(manager, &structure, &mut expected, &mut expected_premises);
    let (mut found, mut found_premises) = (Vec::new(), Vec::new());
    build_store_congruence(manager, &structure, &mut found, &mut found_premises);
    ((expected, expected_premises), (found, found_premises))
}

fn assert_same(roots: &[TermId], manager: &mut TermManager, what: &str) -> usize {
    let ((expected, expected_premises), (found, found_premises)) = both(roots, manager);
    assert_eq!(
        found, expected,
        "{what}: the indexed walk's lemma sequence differs"
    );
    assert_eq!(
        found_premises, expected_premises,
        "{what}: the numeric premise pairs differ"
    );
    found.len()
}

/// `store(base, i_1, v_1) … store(·, i_n, v_n)`: a chain of writes.
fn chain(manager: &mut TermManager, base: TermId, writes: &[(TermId, TermId)]) -> TermId {
    writes.iter().fold(base, |inner, &(index, value)| {
        manager.mk_store(inner, index, value)
    })
}

fn setup(depth: usize) -> (TermManager, TermId, Vec<(TermId, TermId)>) {
    let mut manager = TermManager::new();
    let int = manager.sorts.int_sort;
    let array = manager.sorts.array(int, int);
    let base = manager.mk_var("a1", array);
    let writes = (0..depth)
        .map(|k| {
            (
                manager.mk_var(&format!("i{k}"), int),
                manager.mk_var(&format!("e{k}"), int),
            )
        })
        .collect();
    (manager, base, writes)
}

/// The `storecomm` shape at depth 50: two chains over one base with the
/// writes in opposite orders, compared by one equality.  100 stores, so
/// 4,950 pairs – of which two are eligible: the innermost writes (same
/// base `a1`) and the outermost (the asserted equality).
#[test]
fn the_depth_50_storecomm_shape_yields_the_same_two_instances() {
    let (mut manager, base, writes) = setup(50);
    let forward = chain(&mut manager, base, &writes);
    let backward = chain(
        &mut manager,
        base,
        &writes.iter().rev().copied().collect::<Vec<_>>(),
    );
    let equality = manager.mk_eq(forward, backward);
    let roots = [equality, forward, backward];
    let mut structure = ArrayStructure::default();
    let mut visited = FxHashSet::default();
    for &root in &roots {
        super::super::collect_array_structure(root, true, &manager, &mut visited, &mut structure);
    }
    assert_eq!(structure.store_apps.len(), 100, "two chains of 50 writes");
    assert_eq!(structure.eq_pairs, vec![(forward, backward)]);
    // Sanity on the oracle's count: 2 of C(100, 2).
    assert_eq!(assert_same(&roots, &mut manager, "storecomm depth 50"), 2);
}

/// Stores over several bases, equalities recorded in either operand
/// order and more than once, equalities to non-store arrays, and a pair
/// that is related both ways: the sequence is the filtered loop's.
#[test]
fn mixed_bases_equalities_and_duplicates_keep_the_filtered_sequence() {
    let mut manager = TermManager::new();
    let int = manager.sorts.int_sort;
    let array = manager.sorts.array(int, int);
    let bases: Vec<TermId> = (0..4)
        .map(|b| manager.mk_var(&format!("a{b}"), array))
        .collect();
    let mut stores = Vec::new();
    for (position, &base) in bases.iter().enumerate() {
        for k in 0..7 {
            let index = manager.mk_var(&format!("i{position}-{k}"), int);
            let value = manager.mk_var(&format!("v{position}-{k}"), int);
            stores.push(manager.mk_store(base, index, value));
        }
    }
    let alias = manager.mk_var("alias", array);
    let mut roots: Vec<TermId> = stores.clone();
    // Explicit equalities, each spelled once in each operand order.
    for &(x, y) in &[
        (2usize, 9usize),
        (9, 2),
        (20, 27),
        (27, 20),
        (0, 21),
        (5, 6),
        (6, 5),
    ] {
        roots.push(manager.mk_eq(stores[x], stores[y]));
    }
    // An equality between a store and a plain variable: no pair.
    roots.push(manager.mk_eq(alias, stores[3]));
    roots.push(manager.mk_eq(stores[3], alias));
    let count = assert_same(&roots, &mut manager, "mixed bases");
    // 4 bases × C(7, 2) same-base pairs, plus the cross-base equalities
    // (2, 9), (20, 27), (0, 21); (5, 6) shares base 0 and is related once.
    assert_eq!(count, 4 * 21 + 3);
}

/// More same-base pairs than the cap allows – 40 writes straight over one
/// array, the permutation shape, `C(40, 2) = 780` pairs: both walks stop
/// after `MAX_STORE_PAIRS` instances, on the same pair.
#[test]
fn the_cap_cuts_both_sequences_at_the_same_pair() {
    let (mut manager, base, writes) = setup(40);
    let stores: Vec<TermId> = writes
        .iter()
        .map(|&(index, value)| manager.mk_store(base, index, value))
        .collect();
    assert_eq!(
        assert_same(&stores, &mut manager, "capped"),
        MAX_STORE_PAIRS
    );
}

/// Pseudo-random structures over a few bases with scattered equalities
/// (duplicated and reversed), at several sizes past and short of the cap.
#[test]
fn random_structures_match_the_filtered_sequence() {
    for seed in 1u64..=12 {
        let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut next = move |bound: usize| {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng % bound as u64) as usize
        };
        let mut manager = TermManager::new();
        let int = manager.sorts.int_sort;
        let array = manager.sorts.array(int, int);
        let bases: Vec<TermId> = (0..1 + next(4))
            .map(|b| manager.mk_var(&format!("a{b}"), array))
            .collect();
        let stores: Vec<TermId> = (0..20 + next(45))
            .map(|k| {
                let base = bases[next(bases.len())];
                let index = manager.mk_var(&format!("i{k}"), int);
                let value = manager.mk_var(&format!("v{k}"), int);
                manager.mk_store(base, index, value)
            })
            .collect();
        let mut roots = stores.clone();
        for _ in 0..next(30) {
            let (x, y) = (next(stores.len()), next(stores.len()));
            let (x, y) = if x <= y { (x, y) } else { (y, x) };
            roots.push(manager.mk_eq(stores[x], stores[y]));
            if next(3) == 0 {
                roots.push(manager.mk_eq(stores[y], stores[x]));
            }
        }
        assert_same(&roots, &mut manager, &format!("seed {seed}"));
    }
}
