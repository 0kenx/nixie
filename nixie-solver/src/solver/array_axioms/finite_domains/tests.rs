//! `tests`: tests for `finite_domains`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn malformed_sort_graphs_decline_cardinality() {
    let mut manager = TermManager::new();
    assert_eq!(
        sort_cardinality(&manager, SortId(u32::MAX), 16),
        Cardinality::Unknown
    );
    let zero_width = manager.sorts.bitvec(0);
    assert_eq!(
        sort_cardinality(&manager, zero_width, 16),
        Cardinality::Unknown
    );
    let next = (0..1000)
        .map(SortId)
        .find(|&id| manager.sorts.get(id).is_none())
        .expect("next ID");
    let cyclic = manager.sorts.array(next, manager.sorts.bool_sort);
    assert_eq!(cyclic, next);
    assert_eq!(sort_cardinality(&manager, cyclic, 16), Cardinality::Unknown);
}

#[test]
fn pigeonhole_refutes_only_more_than_the_exact_capacity() {
    let mut manager = TermManager::new();
    let boolean = manager.sorts.bool_sort;
    let array = manager.sorts.array(boolean, boolean);
    let terms: Vec<_> = (0..5)
        .map(|i| manager.mk_var(&format!("a{i}"), array))
        .collect();
    for count in [4, 5] {
        let atom = manager.mk_distinct(terms[..count].iter().copied());
        let structure = ArrayStructure {
            distinct_atoms: vec![atom],
            ..Default::default()
        };
        let mut lemmas = Vec::new();
        build_cardinality_refutations(&mut manager, &structure, &mut lemmas);
        if count == 4 {
            assert!(lemmas.is_empty());
        } else {
            assert_eq!(lemmas, vec![manager.mk_not(atom)]);
        }
    }
}

#[test]
fn finite_array_cardinalities_are_exact_and_never_saturate_downward() {
    let mut manager = TermManager::new();
    let boolean = manager.sorts.bool_sort;
    let bv2 = manager.sorts.bitvec(2);
    let bv1 = manager.sorts.bitvec(1);
    let wide = manager.sorts.bitvec(129);
    let sixteen = manager.sorts.array(bv2, bv1);
    assert_eq!(
        sort_cardinality(&manager, sixteen, 15),
        Cardinality::AboveCap
    );
    assert_eq!(
        sort_cardinality(&manager, sixteen, 16),
        Cardinality::Exact(16)
    );
    assert_eq!(
        sort_cardinality(&manager, wide, usize::MAX),
        Cardinality::AboveCap
    );
    let many = manager.sorts.array(wide, boolean);
    assert_eq!(
        sort_cardinality(&manager, many, usize::MAX),
        Cardinality::AboveCap
    );
    let modes_to_bool = manager
        .sorts
        .array(manager.sorts.rounding_mode_sort, boolean);
    assert_eq!(
        sort_cardinality(&manager, modes_to_bool, 32),
        Cardinality::Exact(32)
    );
    let bool_to_modes = manager
        .sorts
        .array(boolean, manager.sorts.rounding_mode_sort);
    assert_eq!(
        sort_cardinality(&manager, bool_to_modes, 25),
        Cardinality::Exact(25)
    );
    let four = manager.sorts.array(boolean, boolean);
    let nested = manager.sorts.array(four, four);
    assert_eq!(
        sort_cardinality(&manager, nested, 256),
        Cardinality::Exact(256)
    );
    let infinite = manager.sorts.array(boolean, manager.sorts.int_sort);
    assert_eq!(
        sort_cardinality(&manager, infinite, usize::MAX),
        Cardinality::Unknown
    );
    assert_eq!(
        bounded_power(2, usize::MAX, usize::MAX),
        Cardinality::AboveCap
    );
}

#[test]
fn nested_sort_cardinality_uses_a_heap_stack() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut manager = TermManager::new();
            let boolean = manager.sorts.bool_sort;
            let mut sort = boolean;
            for _ in 0..10000 {
                sort = manager.sorts.array(boolean, sort);
            }
            assert_eq!(sort_cardinality(&manager, sort, 16), Cardinality::AboveCap);
        })
        .expect("thread")
        .join()
        .expect("bounded stack");
}

#[test]
fn only_complete_small_domains_are_enumerated() {
    let mut manager = TermManager::new();
    let boolean = manager.sorts.bool_sort;
    assert_eq!(
        enumerable_index_values(&mut manager, boolean).expect("Bool"),
        vec![manager.mk_false(), manager.mk_true()]
    );
    for width in 1..=3 {
        let sort = manager.sorts.bitvec(width);
        let values = enumerable_index_values(&mut manager, sort).expect("small BV");
        assert_eq!(values.len(), 1 << width);
        for (index, value) in values.iter().enumerate() {
            assert_eq!(*value, manager.mk_bitvec(index as u32, width));
        }
    }
    for width in [4, 64, 129] {
        let sort = manager.sorts.bitvec(width);
        assert!(enumerable_index_values(&mut manager, sort).is_none());
    }
}
