//! `tests`: tests for `multi_dimensional`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_array_dimensions() {
    let dims = ArrayDimensions::new(vec![1, 2], 3);
    assert_eq!(dims.num_dims, 2);
    assert!(!dims.is_single_dimensional());
    assert_eq!(dims.get_dimension(0), Some(1));
    assert_eq!(dims.get_dimension(1), Some(2));
    assert_eq!(dims.get_dimension(2), None);
}

#[test]
fn test_multi_dim_select() {
    let select = MultiDimSelect::new(10, vec![1, 2, 3]);
    assert_eq!(select.num_indices(), 3);
    assert!(!select.is_single_dimensional());
    assert_eq!(select.get_index(1), Some(2));
}

#[test]
fn test_multi_dim_manager() {
    let mut mgr = MultiDimArrayManager::new();
    let dims = ArrayDimensions::new(vec![1, 2], 3);
    mgr.register_array(10, dims);

    assert!(mgr.register_select(100, 10, vec![5, 6]).is_ok());
    assert!(mgr.register_select(101, 10, vec![5]).is_err()); // Wrong number of indices

    let selects = mgr.get_selects_on_array(10);
    assert_eq!(selects.len(), 1);
}

#[test]
fn test_flattening_row_major() {
    let mgr = MultiDimArrayManager::new();
    let indices = vec![1, 2, 3];
    let bounds = vec![10, 20, 30];

    let result = mgr.flatten_index(0, &indices, &bounds);
    assert!(result.is_some());
    let flattened = result.expect("test operation should succeed");
    // For row-major: multipliers are [600, 30, 1]
    // index = 1*600 + 2*30 + 3*1 = 663
    assert_eq!(flattened.len(), 3);
}

#[test]
fn test_index_difference_analyzer() {
    let mut analyzer = IndexDifferenceAnalyzer::new();

    analyzer.assert_equal(1, 2);
    analyzer.assert_different(3, 4);

    assert!(analyzer.are_equal(1, 2));
    assert!(analyzer.are_equal(2, 1));
    assert!(analyzer.are_different(3, 4));
    assert!(!analyzer.are_different(1, 2));
}

#[test]
fn test_index_sequence_relation() {
    let mut analyzer = IndexDifferenceAnalyzer::new();
    analyzer.assert_equal(1, 2);
    analyzer.assert_different(5, 6);

    let rel1 = analyzer.analyze_sequences(&[1, 3], &[2, 3]);
    assert!(matches!(rel1, IndexSequenceRelation::Unknown));

    let rel2 = analyzer.analyze_sequences(&[5, 3], &[6, 3]);
    assert!(matches!(rel2, IndexSequenceRelation::HasDifference(_)));
}

#[test]
fn test_dimension_iterator() {
    let mut iter = DimensionIterator::new(vec![2, 3]);

    let mut count = 0;
    while let Some(_indices) = iter.next_indices() {
        count += 1;
    }

    assert_eq!(count, 6); // 2 * 3 = 6 combinations
    assert_eq!(iter.total_combinations(), 6);
}

#[test]
fn test_dimension_iterator_empty() {
    let mut iter = DimensionIterator::new(vec![]);
    assert!(iter.is_done());
    assert!(iter.next_indices().is_none());
}

#[test]
fn test_multi_dim_store() {
    let store = MultiDimStore::new(10, vec![1, 2], 100);
    assert_eq!(store.num_indices(), 2);
    assert!(!store.is_single_dimensional());
}

#[test]
fn test_dimension_bounds() {
    let mut mgr = MultiDimArrayManager::new();
    mgr.set_dimension_bounds(10, vec![Some(5), Some(10), None]);

    let bounds = mgr.get_dimension_bounds(10);
    assert!(bounds.is_some());
    assert_eq!(bounds.expect("test operation should succeed").len(), 3);
}

#[test]
fn test_push_pop_context() {
    let mut mgr = MultiDimArrayManager::new();
    let dims = ArrayDimensions::new(vec![1], 2);

    mgr.register_array(10, dims.clone());
    let ctx = mgr.push();

    mgr.register_array(20, dims);
    mgr.register_select(100, 10, vec![5])
        .expect("test operation should succeed");

    mgr.pop(&ctx);
    assert_eq!(mgr.md_selects.len(), 0);
}

#[test]
fn test_compatibility() {
    let dims1 = ArrayDimensions::new(vec![1, 2], 3);
    let dims2 = ArrayDimensions::new(vec![1, 2], 3);
    let dims3 = ArrayDimensions::new(vec![1, 2], 4);

    assert!(dims1.is_compatible_with(&dims2));
    assert!(!dims1.is_compatible_with(&dims3));
}

#[test]
fn test_indices_equal() {
    let mgr = MultiDimArrayManager::new();
    let eq_check = |a: u32, b: u32| a == b;

    assert!(mgr.indices_equal(&[1, 2, 3], &[1, 2, 3], &eq_check));
    assert!(!mgr.indices_equal(&[1, 2, 3], &[1, 2, 4], &eq_check));
}

#[test]
fn test_indices_differ() {
    let mgr = MultiDimArrayManager::new();
    let diseq_check = |a: u32, b: u32| a != b && (a == 5 || b == 5);

    assert!(mgr.indices_differ(&[5, 2], &[6, 2], &diseq_check));
    assert!(!mgr.indices_differ(&[1, 2], &[1, 2], &diseq_check));
}
