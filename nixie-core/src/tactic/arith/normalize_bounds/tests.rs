//! `tests`: tests for `normalize_bounds`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_init() {
    let t = NormalizeBoundsTactic::new();
    assert_eq!(t.stats.bounds_extracted, 0);
    assert_eq!(t.stats.conflicts_detected, 0);
}

#[test]
fn test_update_lower_bound_keeps_tightest() {
    let mut t = NormalizeBoundsTactic::new();

    t.update_lower_bound(
        "x".into(),
        BoundValue {
            value: BigRational::from_integer(BigInt::from(3)),
            strict: false,
        },
    );
    // A looser bound should be discarded.
    t.update_lower_bound(
        "x".into(),
        BoundValue {
            value: BigRational::from_integer(BigInt::from(1)),
            strict: false,
        },
    );

    let info = t.bounds.get("x").expect("variable must be present");
    let lo = info.lower.as_ref().expect("lower bound must be set");
    assert_eq!(lo.value, BigRational::from_integer(BigInt::from(3)));
    assert_eq!(t.stats.redundant_eliminated, 1);
}

#[test]
fn test_conflict_detection() {
    let mut t = NormalizeBoundsTactic::new();

    t.bounds.insert(
        "y".into(),
        BoundInfo {
            lower: Some(BoundValue {
                value: BigRational::from_integer(BigInt::from(10)),
                strict: false,
            }),
            upper: Some(BoundValue {
                value: BigRational::from_integer(BigInt::from(5)),
                strict: false,
            }),
        },
    );

    assert!(t.check_conflicts().is_some());
}

#[test]
fn test_bound_type_and_normalized_bounds() {
    // Just verify the public types compile and can be constructed.
    let _bt = BoundType::Lower;
    let _nb = NormalizedBounds {
        var: "z".into(),
        lower: None,
        upper: Some(BoundValue {
            value: BigRational::from_integer(BigInt::from(7)),
            strict: true,
        }),
    };
    let _cfg = NormalizeBoundsConfig {
        derive_transitive: true,
    };
}
