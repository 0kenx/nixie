//! `tests`: tests for `array_eager_expand`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_eager_expand_config_default() {
    let config = EagerExpandConfig::default();
    assert!(config.enabled);
    assert_eq!(config.max_domain_size, 10);
}

#[test]
fn test_eager_expander_creation() {
    let expander = EagerArrayExpander::new();
    assert_eq!(expander.stats().arrays_expanded, 0);
}

#[test]
fn test_record_access() {
    let mut expander = EagerArrayExpander::new();

    let array = TermId::new(1);

    expander.record_access(array);
    expander.record_access(array);
    expander.record_access(array);

    assert_eq!(expander.access_counts.get(&array), Some(&3));
}

#[test]
fn test_should_expand_small_domain() {
    let mut expander = EagerArrayExpander::new();

    let array = TermId::new(1);

    // Need enough accesses
    for _ in 0..3 {
        expander.record_access(array);
    }

    assert!(expander.should_expand(array, 5));
    assert!(!expander.should_expand(array, 100)); // Too large
}

#[test]
fn test_should_expand_disabled() {
    let config = EagerExpandConfig {
        enabled: false,
        ..Default::default()
    };
    let expander = EagerArrayExpander::with_config(config);

    assert!(!expander.should_expand(TermId::new(1), 5));
}

#[test]
fn test_is_expanded() {
    let mut expander = EagerArrayExpander::new();
    let mut tm = TermManager::new();

    let array = TermId::new(1);
    let sort = tm.sorts.int_sort;

    assert!(!expander.is_expanded(array));

    let _result = expander.expand_array(array, vec![0, 1, 2], sort, &mut tm);

    assert!(expander.is_expanded(array));
    assert_eq!(expander.stats().arrays_expanded, 1);
    assert_eq!(expander.stats().elements_created, 3);
}

#[test]
fn test_get_element() {
    let mut expander = EagerArrayExpander::new();
    let mut tm = TermManager::new();

    let array = TermId::new(1);
    let sort = tm.sorts.int_sort;

    let _result = expander.expand_array(array, vec![0, 1, 2], sort, &mut tm);

    // Elements should exist
    assert!(expander.get_element(array, 0).is_some());
    assert!(expander.get_element(array, 1).is_some());
    assert!(expander.get_element(array, 2).is_some());
    assert!(expander.get_element(array, 3).is_none()); // Not in domain
}

#[test]
fn test_stats_reset() {
    let mut expander = EagerArrayExpander::new();

    expander.stats.arrays_expanded = 10;
    expander.stats.elements_created = 50;

    expander.reset_stats();

    assert_eq!(expander.stats().arrays_expanded, 0);
    assert_eq!(expander.stats().elements_created, 0);
}

#[test]
fn test_clear() {
    let mut expander = EagerArrayExpander::new();
    let mut tm = TermManager::new();

    let array = TermId::new(1);
    let sort = tm.sorts.int_sort;

    expander
        .expand_array(array, vec![0, 1, 2], sort, &mut tm)
        .expect("test operation should succeed");
    expander.record_access(array);

    assert!(!expander.expanded.is_empty());
    assert!(!expander.access_counts.is_empty());

    expander.clear();

    assert!(expander.expanded.is_empty());
    assert!(expander.access_counts.is_empty());
}
