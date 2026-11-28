//! `tests`: tests for `cutting_planes_extended`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::Zero;

#[test]
fn test_generatorerator_creation() {
    let generator = ExtendedCuttingPlaneGenerator::default_config();
    assert_eq!(generator.stats().mig_cuts, 0);
}

#[test]
fn test_add_vars() {
    let mut generator = ExtendedCuttingPlaneGenerator::default_config();

    generator.add_integer_var(0);
    generator.add_binary_var(1);

    assert!(generator.integer_vars.contains(&0));
    assert!(generator.binary_vars.contains(&1));
}

#[test]
fn test_generatorerate_mig_cut() {
    let mut generator = ExtendedCuttingPlaneGenerator::default_config();

    let row = FxHashMap::default();
    let rhs = BigRational::zero();

    let cut = generator.generatorerate_mig_cut(&row, &rhs);

    assert_eq!(generator.stats().mig_cuts, 1);
    // Note: returns None in simplified implementation
    assert!(cut.is_none());
}

#[test]
fn test_stats() {
    let mut generator = ExtendedCuttingPlaneGenerator::default_config();

    generator.stats.mig_cuts = 5;
    generator.stats.cover_cuts = 3;

    assert_eq!(generator.stats().mig_cuts, 5);
    assert_eq!(generator.stats().cover_cuts, 3);

    generator.reset_stats();
    assert_eq!(generator.stats().mig_cuts, 0);
}
