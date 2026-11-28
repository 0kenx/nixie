//! `tests`: tests for `propagate_ineqs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = PropagateIneqsTactic::default_config();
    assert_eq!(tactic.stats().iterations, 0);
}

#[test]
fn test_add_bound() {
    let mut tactic = PropagateIneqsTactic::default_config();

    let bound = Bound {
        var: 0,
        value: BigRational::from_integer(10.into()),
        kind: BoundKind::Upper,
        origin: None,
    };

    tactic.add_bound(bound);

    let bounds = tactic.get_bounds(0).expect("test operation should succeed");
    assert_eq!(bounds.1, Some(BigRational::from_integer(10.into())));
}

#[test]
fn test_conflict_detection() {
    let mut tactic = PropagateIneqsTactic::default_config();

    // Add lower bound x ≥ 10
    tactic.add_bound(Bound {
        var: 0,
        value: BigRational::from_integer(10.into()),
        kind: BoundKind::Lower,
        origin: None,
    });

    // Add upper bound x ≤ 5 (conflict!)
    tactic.add_bound(Bound {
        var: 0,
        value: BigRational::from_integer(5.into()),
        kind: BoundKind::Upper,
        origin: None,
    });

    // Propagate should detect conflict
    let result = tactic.propagate();
    assert!(matches!(result, Err(PropagateIneqsError::Conflict)));
}

#[test]
fn test_consistency_check() {
    let mut tactic = PropagateIneqsTactic::default_config();

    tactic.add_bound(Bound {
        var: 0,
        value: BigRational::from_integer(5.into()),
        kind: BoundKind::Lower,
        origin: None,
    });

    tactic.add_bound(Bound {
        var: 0,
        value: BigRational::from_integer(10.into()),
        kind: BoundKind::Upper,
        origin: None,
    });

    assert!(tactic.is_consistent());
}

#[test]
fn test_stats() {
    let tactic = PropagateIneqsTactic::default_config();
    assert_eq!(tactic.stats().bounds_propagated, 0);
}
