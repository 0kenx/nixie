//! `derived_equality_tests`: tests for `array_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn witness_recognition_matches_the_reserved_mint_only() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let sort = tm.sorts.array(int, int);
    let a = tm.mk_var("a", sort);
    let b = tm.mk_var("b", sort);
    let witness = extensionality_witness(&mut tm, a, b, int);
    let source = tm.mk_var("!nixie!ext!1!2", int);
    assert!(is_extensionality_witness(witness, &tm));
    assert!(!is_extensionality_witness(source, &tm));
}

#[test]
fn an_existing_witness_does_not_spend_the_next_rounds_budget() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let array = tm.sorts.array(int, int);
    let a = tm.mk_var("a", array);
    let b = tm.mk_var("b", array);
    let equality = tm.mk_eq(a, b);
    let mut structure = ArrayStructure::default();
    collect_array_structure(
        equality,
        true,
        &tm,
        &mut FxHashSet::default(),
        &mut structure,
    );
    let separated = FxHashSet::from_iter([unordered_pair(a, b)]);
    let mut candidates = Vec::new();
    let mut budget = WitnessBudget::default();
    build_extensionality_and_congruence(
        &mut tm,
        &structure,
        &separated,
        &[],
        ReadCongruence {
            pairs: &FxHashSet::default(),
            euf: None,
        },
        &FxHashSet::default(),
        &mut candidates,
        &mut budget,
        &mut Vec::new(),
        &FxHashSet::default(),
    );
    assert_eq!(budget.used, 1);
    assert_eq!(candidates.len(), 1);
    let existing = candidates.drain(..).collect();
    budget.used = MAX_ARRAY_WITNESS_PAIRS;
    build_extensionality_and_congruence(
        &mut tm,
        &structure,
        &separated,
        &[],
        ReadCongruence {
            pairs: &FxHashSet::default(),
            euf: None,
        },
        &existing,
        &mut candidates,
        &mut budget,
        &mut Vec::new(),
        &FxHashSet::default(),
    );
    assert_eq!(budget.used, MAX_ARRAY_WITNESS_PAIRS);
    assert!(!budget.exhausted);
    assert!(candidates.is_empty());
}

#[test]
fn a_derived_array_equality_materializes_its_read_consequence() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let array = tm.sorts.array(int, int);
    let a = tm.mk_var("a", array);
    let b = tm.mk_var("b", array);
    let i = tm.mk_var("i", int);
    let read_a = tm.mk_select(a, i);
    let equality = tm.mk_eq(a, b);
    let mut structure = ArrayStructure::default();
    let mut visited = FxHashSet::default();
    collect_array_structure(equality, false, &tm, &mut visited, &mut structure);
    collect_array_structure(read_a, true, &tm, &mut visited, &mut structure);
    assert!(structure.input_eq_pairs.is_empty());
    let mut candidates = Vec::new();
    let mut budget = WitnessBudget {
        used: 0,
        exhausted: false,
    };
    build_extensionality_and_congruence(
        &mut tm,
        &structure,
        &FxHashSet::default(),
        &[],
        ReadCongruence {
            pairs: &FxHashSet::from_iter([unordered_pair(a, b)]),
            euf: None,
        },
        &FxHashSet::default(),
        &mut candidates,
        &mut budget,
        &mut Vec::new(),
        &FxHashSet::default(),
    );
    let read_b = tm.mk_select(b, i);
    let reads_equal = tm.mk_eq(read_a, read_b);
    let consequence = tm.mk_implies(equality, reads_equal);
    assert!(candidates.contains(&consequence));
    assert_eq!(budget.used, 0);
}
