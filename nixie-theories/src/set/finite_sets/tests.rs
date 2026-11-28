//! `tests`: tests for `finite_sets`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::SetSort;
use super::*;

#[test]
fn test_generate_subsets_deep_candidate_list_small_stack() {
    // The include/exclude recursion nests once per candidate, i.e. once per
    // element of a caller-supplied domain, and returns nothing -- there is
    // no channel on which a depth cap could report dropped subsets. With
    // `size == 1` the enumeration is linear (one singleton per candidate)
    // while the exclude spine is as deep as the domain, which isolates the
    // depth from the inherent 2^n blow-up. Run on a deliberately small
    // (128 KiB) stack: a stack overflow aborts the process, so "the thread
    // returned at all" is part of the assertion. The stack size and `count`
    // are scaled together and only their ratio (~21 bytes per level)
    // matters -- never raise one without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let count: u32 = 12_500;
            let candidates: Vec<u32> = (0..count).collect();
            let enumerator = FiniteSetEnumerator::new(SetEnumConfig::default());
            let must = FxHashSet::default();
            let mut results = Vec::new();

            enumerator.generate_subsets(&candidates, 1, &must, &mut results);

            assert_eq!(results.len() as u32, count);
            // Include-before-exclude order: singleton {0} comes first.
            assert!(results[0].contains(0));
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a large candidate list must not overflow a 128 KiB stack");
}

#[test]
fn test_generate_subsets_exact_enumeration_and_order() {
    // Semantic pin for the iterative rewrite: same subsets, same order,
    // and the mandatory members are merged into every result.
    let enumerator = FiniteSetEnumerator::new(SetEnumConfig::default());
    let candidates = vec![1u32, 2, 3];
    let mut must = FxHashSet::default();
    must.insert(9u32);
    let mut results = Vec::new();

    enumerator.generate_subsets(&candidates, 2, &must, &mut results);

    let observed: Vec<Vec<u32>> = results
        .iter()
        .map(|set| {
            let mut elements: Vec<u32> = set.elements.iter().copied().collect();
            elements.sort_unstable();
            elements
        })
        .collect();
    assert_eq!(observed, vec![vec![1, 2, 9], vec![1, 3, 9], vec![2, 3, 9]]);
}

#[test]
fn test_enum_set_empty() {
    let set = EnumSet::empty();
    assert!(set.is_empty());
    assert_eq!(set.cardinality(), Some(0));
}

#[test]
fn test_enum_set_singleton() {
    let set = EnumSet::singleton(42);
    assert!(!set.is_empty());
    assert_eq!(set.cardinality(), Some(1));
    assert!(set.contains(42));
}

#[test]
fn test_enum_set_union() {
    let set1 = EnumSet::singleton(1);
    let set2 = EnumSet::singleton(2);

    let union = set1.union(&set2);
    assert_eq!(union.cardinality(), Some(2));
    assert!(union.contains(1));
    assert!(union.contains(2));
}

#[test]
fn test_enum_set_intersection() {
    let mut elements1 = FxHashSet::default();
    elements1.insert(1);
    elements1.insert(2);
    elements1.insert(3);
    let set1 = EnumSet::from_elements(elements1);

    let mut elements2 = FxHashSet::default();
    elements2.insert(2);
    elements2.insert(3);
    elements2.insert(4);
    let set2 = EnumSet::from_elements(elements2);

    let intersection = set1.intersection(&set2);
    assert_eq!(intersection.cardinality(), Some(2));
    assert!(intersection.contains(2));
    assert!(intersection.contains(3));
}

#[test]
fn test_enum_set_difference() {
    let mut elements1 = FxHashSet::default();
    elements1.insert(1);
    elements1.insert(2);
    elements1.insert(3);
    let set1 = EnumSet::from_elements(elements1);

    let mut elements2 = FxHashSet::default();
    elements2.insert(2);
    elements2.insert(3);
    let set2 = EnumSet::from_elements(elements2);

    let difference = set1.difference(&set2);
    assert_eq!(difference.cardinality(), Some(1));
    assert!(difference.contains(1));
}

#[test]
fn test_enum_set_subset() {
    let set1 = EnumSet::singleton(1);

    let mut elements2 = FxHashSet::default();
    elements2.insert(1);
    elements2.insert(2);
    let set2 = EnumSet::from_elements(elements2);

    assert!(set1.is_subset(&set2));
    assert!(!set2.is_subset(&set1));
}

#[test]
fn test_finite_set_enumerator() {
    let config = SetEnumConfig::default();
    let mut enumerator = FiniteSetEnumerator::new(config);

    let var = SetVar::new(SetVarId(0), "S".to_string(), SetSort::IntSet, 0);
    let result = enumerator.enumerate(&var);
    assert!(result.is_ok());
}

#[test]
fn test_enumerate_with_must_members() {
    let config = SetEnumConfig::default();
    let mut enumerator = FiniteSetEnumerator::new(config);

    let mut var = SetVar::new(SetVarId(0), "S".to_string(), SetSort::IntSet, 0);
    var.add_must_member(1);
    var.add_must_member(2);

    let result = enumerator
        .enumerate(&var)
        .expect("test operation should succeed");
    assert!(result.contains(1));
    assert!(result.contains(2));
}

#[test]
fn test_enumerate_with_cardinality() {
    let config = SetEnumConfig::default();
    let mut enumerator = FiniteSetEnumerator::new(config);

    let mut var = SetVar::new(SetVarId(0), "S".to_string(), SetSort::IntSet, 0);
    var.add_must_member(1);
    var.tighten_lower_card(3);
    var.tighten_upper_card(3);

    let mut may = FxHashSet::default();
    may.insert(1);
    may.insert(2);
    may.insert(3);
    may.insert(4);
    var.may_members = Some(may);

    let result = enumerator
        .enumerate(&var)
        .expect("test operation should succeed");
    assert_eq!(result.cardinality(), Some(3));
    assert!(result.contains(1));
}

#[test]
fn test_enumerate_all() {
    let config = SetEnumConfig::default();
    let mut enumerator = FiniteSetEnumerator::new(config);

    let mut var = SetVar::new(SetVarId(0), "S".to_string(), SetSort::IntSet, 0);

    let mut may = FxHashSet::default();
    may.insert(1);
    may.insert(2);
    var.may_members = Some(may);

    var.tighten_lower_card(0);
    var.tighten_upper_card(2);

    let results = enumerator
        .enumerate_all(&var)
        .expect("test operation should succeed");
    // Should generate: {}, {1}, {2}, {1,2}
    assert!(results.len() <= 4);
}

#[test]
fn test_verify() {
    let config = SetEnumConfig::default();
    let enumerator = FiniteSetEnumerator::new(config);

    let mut var = SetVar::new(SetVarId(0), "S".to_string(), SetSort::IntSet, 0);
    var.add_must_member(1);
    var.add_must_not_member(3);

    let mut set = EnumSet::empty();
    set.insert(1);
    set.insert(2);

    assert!(enumerator.verify(&set, &var));

    set.insert(3);
    assert!(!enumerator.verify(&set, &var)); // Contains must_not_member
}

#[test]
fn test_enum_set_from_range() {
    let set = EnumSet::from_range(0, 5);
    assert_eq!(set.cardinality(), Some(5));
    assert!(set.contains(0));
    assert!(set.contains(4));
    assert!(!set.contains(5));
}

#[test]
fn test_enum_set_to_sorted_vec() {
    let mut elements = FxHashSet::default();
    elements.insert(3);
    elements.insert(1);
    elements.insert(2);
    let set = EnumSet::from_elements(elements);

    let vec = set.to_sorted_vec();
    assert_eq!(vec, vec![1, 2, 3]);
}
