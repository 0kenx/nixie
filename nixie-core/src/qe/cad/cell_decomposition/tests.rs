//! `tests`: tests for `cell_decomposition`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_rational::BigRational;
use num_traits::{One, Zero};

#[test]
fn test_decomposition_creation() {
    let decomp = CellDecomposition::default_config(3);
    assert_eq!(decomp.num_cells(), 0);
}

#[test]
fn test_add_cell() {
    let mut decomp = CellDecomposition::default_config(2);

    let sample = SamplePoint::new(vec![BigRational::zero()]);
    let id = decomp
        .add_cell(1, None, CellType::Section, sample)
        .expect("failed to add cell");

    assert_eq!(decomp.num_cells(), 1);
    assert!(decomp.get_cell(id).is_some());
}

#[test]
fn test_parent_child() {
    let mut decomp = CellDecomposition::default_config(2);

    let sample1 = SamplePoint::new(vec![BigRational::zero()]);
    let parent_id = decomp
        .add_cell(0, None, CellType::Section, sample1)
        .expect("failed");

    let sample2 = SamplePoint::new(vec![BigRational::zero(), BigRational::one()]);
    let child_id = decomp
        .add_cell(1, Some(parent_id), CellType::Section, sample2)
        .expect("failed");

    let parent = decomp
        .get_cell(parent_id)
        .expect("test operation should succeed");
    assert_eq!(parent.children, vec![child_id]);

    let child = decomp
        .get_cell(child_id)
        .expect("test operation should succeed");
    assert_eq!(child.parent, Some(parent_id));
}

#[test]
fn test_remove_cell() {
    let mut decomp = CellDecomposition::default_config(2);

    let sample = SamplePoint::new(vec![BigRational::zero()]);
    let id = decomp
        .add_cell(1, None, CellType::Section, sample)
        .expect("failed");

    assert_eq!(decomp.num_cells(), 1);

    decomp.remove_cell(id);
    assert_eq!(decomp.num_cells(), 0);
}

#[test]
fn test_pruning() {
    let mut decomp = CellDecomposition::default_config(2);

    let sample = SamplePoint::new(vec![BigRational::zero()]);
    let id = decomp
        .add_cell(1, None, CellType::Section, sample)
        .expect("failed");

    decomp.set_satisfies(id, false);
    decomp.prune_unsatisfying();

    assert_eq!(decomp.num_cells(), 0);
}

#[test]
fn test_stats() {
    let decomp = CellDecomposition::default_config(3);
    assert_eq!(decomp.stats().cells_created, 0);
}
