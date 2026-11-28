//! `tests`: tests for `plugin`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_creation() {
    let plugin = ArrayQePlugin::new();
    assert_eq!(plugin.stats().vars_eliminated, 0);
}

#[test]
fn test_extract_index_set() {
    let mut plugin = ArrayQePlugin::new();

    let constraints = vec![
        ArrayConstraint::Select {
            array: 0,
            index: 1,
            value: 2,
        },
        ArrayConstraint::Select {
            array: 0,
            index: 3,
            value: 4,
        },
    ];

    plugin.extract_index_set(&constraints);

    assert!(plugin.get_index_set().contains(&1));
    assert!(plugin.get_index_set().contains(&3));
    assert_eq!(plugin.get_index_set().len(), 2);
}

#[test]
fn test_eliminate() {
    let mut plugin = ArrayQePlugin::new();

    let constraints = vec![ArrayConstraint::Equal { arr1: 0, arr2: 1 }];

    let result = plugin.eliminate(0, &constraints);

    assert_eq!(result.len(), 1);
    assert_eq!(plugin.stats().vars_eliminated, 1);
}

#[test]
fn test_extensionality() {
    let mut plugin = ArrayQePlugin::new();

    let constraints = vec![ArrayConstraint::Equal { arr1: 0, arr2: 1 }];

    plugin.add_extensionality_lemmas(&constraints);

    assert_eq!(plugin.stats().extensionality_lemmas, 1);
}

#[test]
fn test_clear() {
    let mut plugin = ArrayQePlugin::new();

    plugin.index_set.insert(1);
    plugin.index_set.insert(2);

    plugin.clear();

    assert!(plugin.index_set.is_empty());
}
