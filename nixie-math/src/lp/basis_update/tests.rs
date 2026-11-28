//! `tests`: tests for `basis_update`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_basis_creation() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    assert_eq!(basis.size(), 2);
    assert!(basis.is_basic(0));
    assert!(!basis.is_basic(2));
}

#[test]
fn test_updater_creation() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let updater = BasisUpdater::default_config(basis);
    assert_eq!(updater.stats().updates, 0);
}

#[test]
fn test_pivot() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let mut updater = BasisUpdater::default_config(basis);

    // Pivot: var 2 enters, var 0 leaves
    updater.pivot(2, 0);

    assert!(updater.basis().is_basic(2));
    assert!(!updater.basis().is_basic(0));
    assert_eq!(updater.stats().updates, 1);
}

#[test]
fn test_refactorization() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let config = BasisUpdateConfig {
        refactorize_freq: 2,
        ..Default::default()
    };
    let mut updater = BasisUpdater::new(basis, config);

    // Perform 3 pivots (should trigger refactorization)
    updater.pivot(2, 0);
    updater.pivot(3, 1);
    updater.pivot(0, 2);

    assert!(updater.stats().refactorizations > 0);
}

#[test]
fn test_eta_matrices() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let mut updater = BasisUpdater::default_config(basis);

    updater.pivot(2, 0);

    assert_eq!(updater.stats().eta_matrices, 1);
}

#[test]
fn test_stability_check() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let mut updater = BasisUpdater::default_config(basis);

    assert!(updater.check_stability());
}

#[test]
fn test_stats() {
    let basis = Basis::new(vec![0, 1], vec![2, 3]);
    let mut updater = BasisUpdater::default_config(basis);

    updater.pivot(2, 0);
    assert_eq!(updater.stats().updates, 1);

    updater.reset_stats();
    assert_eq!(updater.stats().updates, 0);
}
