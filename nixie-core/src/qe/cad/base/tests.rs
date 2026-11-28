//! `tests`: tests for `base`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_base_case_creation() {
    let base = BaseCase::default_config();
    assert_eq!(base.stats().cells_created, 0);
}

#[test]
fn test_decompose_no_roots() {
    let mut base = BaseCase::default_config();

    // No projection polynomials
    let cells = base.decompose(vec![]);

    // Should create 1 sector covering all of R^1
    assert_eq!(cells.len(), 1);
    assert_eq!(cells[0].cell_type, CellType::Sector);
    assert_eq!(cells[0].dimension, 1);
}

#[test]
fn test_create_cells_single_root() {
    let mut base = BaseCase::default_config();

    let roots = vec![rat(0)];
    let cells = base.create_cells(roots);

    // Should create: sector, section, sector (3 cells)
    assert_eq!(cells.len(), 3);
    assert_eq!(cells[0].cell_type, CellType::Sector); // (-inf, 0)
    assert_eq!(cells[1].cell_type, CellType::Section); // {0}
    assert_eq!(cells[2].cell_type, CellType::Sector); // (0, +inf)
}

#[test]
fn test_create_cells_multiple_roots() {
    let mut base = BaseCase::default_config();

    let roots = vec![rat(-1), rat(0), rat(1)];
    let cells = base.create_cells(roots);

    // Should create: S S S S S S S (7 cells: 4 sectors, 3 sections)
    assert_eq!(cells.len(), 7);

    // Check pattern
    assert_eq!(cells[0].cell_type, CellType::Sector); // (-inf, -1)
    assert_eq!(cells[1].cell_type, CellType::Section); // {-1}
    assert_eq!(cells[2].cell_type, CellType::Sector); // (-1, 0)
    assert_eq!(cells[3].cell_type, CellType::Section); // {0}
    assert_eq!(cells[4].cell_type, CellType::Sector); // (0, 1)
    assert_eq!(cells[5].cell_type, CellType::Section); // {1}
    assert_eq!(cells[6].cell_type, CellType::Sector); // (1, +inf)
}

#[test]
fn test_sample_points() {
    let mut base = BaseCase::default_config();

    let roots = vec![rat(0), rat(2)];
    let cells = base.create_cells(roots);

    // Check sample points
    assert!(cells[0].sample_point[0] < rat(0)); // Before 0
    assert_eq!(cells[1].sample_point[0], rat(0)); // At 0
    assert!(cells[2].sample_point[0] > rat(0) && cells[2].sample_point[0] < rat(2)); // Between 0 and 2
    assert_eq!(cells[3].sample_point[0], rat(2)); // At 2
    assert!(cells[4].sample_point[0] > rat(2)); // After 2
}

#[test]
fn test_stats() {
    let mut base = BaseCase::default_config();

    let roots = vec![rat(-1), rat(1)];
    let _ = base.create_cells(roots);

    assert_eq!(base.stats().cells_created, 5); // 3 sectors + 2 sections
}
