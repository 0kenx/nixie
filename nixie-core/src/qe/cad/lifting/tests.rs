//! `tests`: tests for `lifting`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_engine_creation() {
    let engine = LiftingEngine::default_config();
    assert_eq!(engine.stats().cells_created, 0);
}

#[test]
fn test_create_cell() {
    let mut engine = LiftingEngine::default_config();

    let parent = Cell {
        dimension: 0,
        sample_point: vec![],
        defining_polynomials: vec![],
        cell_type: CellType::Sector,
        index: 0,
    };

    let new_cell = engine.create_cell(&parent, vec![rat(1)], CellType::Section);

    assert_eq!(new_cell.dimension, 1);
    assert_eq!(new_cell.sample_point.len(), 1);
    assert_eq!(new_cell.cell_type, CellType::Section);
}

#[test]
fn test_lift_cell_no_roots() {
    let mut engine = LiftingEngine::default_config();

    let cell = Cell {
        dimension: 0,
        sample_point: vec![],
        defining_polynomials: vec![],
        cell_type: CellType::Sector,
        index: 0,
    };

    let projection_polys = vec![]; // No polynomials -> no roots

    let lifted = engine.lift_cell(&cell, &projection_polys, 0);

    // Should create 1 sector (entire R^1)
    assert_eq!(lifted.len(), 1);
    assert_eq!(lifted[0].cell_type, CellType::Sector);
}

#[test]
fn test_sample_point_selection() {
    let engine = LiftingEngine::default_config();

    let cell = Cell {
        dimension: 0,
        sample_point: vec![],
        defining_polynomials: vec![],
        cell_type: CellType::Sector,
        index: 0,
    };

    let sample_before = engine.choose_sample_point_before(&rat(5), &cell);
    assert_eq!(sample_before.len(), 1);
    assert!(sample_before[0] < rat(5));

    let sample_between = engine.choose_sample_point_between(&rat(1), &rat(5), &cell);
    assert_eq!(sample_between.len(), 1);
    assert!(sample_between[0] > rat(1) && sample_between[0] < rat(5));

    let sample_after = engine.choose_sample_point_after(&rat(5), &cell);
    assert_eq!(sample_after.len(), 1);
    assert!(sample_after[0] > rat(5));
}

#[test]
fn test_total_cells() {
    let mut engine = LiftingEngine::default_config();

    let cell1 = Cell {
        dimension: 1,
        sample_point: vec![rat(0)],
        defining_polynomials: vec![],
        cell_type: CellType::Sector,
        index: 0,
    };

    let cell2 = Cell {
        dimension: 1,
        sample_point: vec![rat(1)],
        defining_polynomials: vec![],
        cell_type: CellType::Section,
        index: 1,
    };

    engine.cells_by_dimension.insert(1, vec![cell1, cell2]);

    assert_eq!(engine.total_cells(), 2);
}
