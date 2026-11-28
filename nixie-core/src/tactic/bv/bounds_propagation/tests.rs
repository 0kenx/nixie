//! `tests`: tests for `bounds_propagation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_init() {
    let t = BvBoundsPropagation::new();
    assert_eq!(t.stats.bounds_computed, 0);
    assert_eq!(t.stats.conflicts_detected, 0);
}

#[test]
fn test_bv_add_no_overflow() {
    let a = BvInterval {
        lower: BigUint::from(5u32),
        upper: BigUint::from(10u32),
        width: 8,
    };
    let b = BvInterval {
        lower: BigUint::from(2u32),
        upper: BigUint::from(4u32),
        width: 8,
    };
    let r = bv_add(&a, &b);
    assert_eq!(r.lower, BigUint::from(7u32));
    assert_eq!(r.upper, BigUint::from(14u32));
    assert_eq!(r.width, 8);
}

#[test]
fn test_bv_not_zero() {
    // width=8, mask=0xFF; NOT [0, 0] = [0xFF, 0xFF]
    let a = BvInterval {
        lower: BigUint::zero(),
        upper: BigUint::zero(),
        width: 8,
    };
    let r = bv_not(&a);
    assert_eq!(r.lower, BigUint::from(0xFFu32));
    assert_eq!(r.upper, BigUint::from(0xFFu32));
}

#[test]
fn test_bv_and_upper() {
    let a = BvInterval {
        lower: BigUint::zero(),
        upper: BigUint::from(10u32),
        width: 8,
    };
    let b = BvInterval {
        lower: BigUint::zero(),
        upper: BigUint::from(6u32),
        width: 8,
    };
    let r = bv_and(&a, &b);
    assert_eq!(r.upper, BigUint::from(6u32));
}

#[test]
fn test_full_range() {
    let r = full_range(8);
    assert_eq!(r.lower, BigUint::zero());
    assert_eq!(r.upper, BigUint::from(255u32));
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so a recursive walk over a deep term would abort instead of getting
/// away with the main thread's much larger stack.
fn run_with_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(body)
        .expect("thread spawn should succeed")
        .join()
        .expect("deep-nesting walk must not overflow the stack");
}

#[test]
fn test_compute_bounds_handles_deeply_nested_terms() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut tm = TermManager::new();
        let bv8 = tm.sorts.bitvec(8);
        let one = tm.mk_bitvec(1u64, 8);

        // `intern_term` bypasses `mk_bv_*`'s constant folding, so the
        // chain really is 50k operator nodes deep.
        let mut current = one;
        for _ in 0..DEPTH {
            current = tm.intern_term(TermKind::BvAdd(current, one), bv8);
        }

        let mut prop = BvBoundsPropagation::new();
        let interval = prop
            .compute_bounds(current, &tm)
            .expect("deep bounds computation should succeed");
        assert_eq!(interval.width, 8);
    });
}

#[test]
fn test_compute_bounds_folds_constants_exactly() {
    let mut tm = TermManager::new();
    let bv8 = tm.sorts.bitvec(8);
    let five = tm.mk_bitvec(5u64, 8);
    let ten = tm.mk_bitvec(10u64, 8);
    let sum = tm.intern_term(TermKind::BvAdd(five, ten), bv8);

    let mut prop = BvBoundsPropagation::new();
    let interval = prop
        .compute_bounds(sum, &tm)
        .expect("bounds computation should succeed");

    assert_eq!(interval.lower, BigUint::from(15u32));
    assert_eq!(interval.upper, BigUint::from(15u32));
    assert_eq!(interval.width, 8);

    // The memo is consulted per node, so a second query is a pure lookup.
    let before = prop.stats().bounds_computed;
    let again = prop
        .compute_bounds(sum, &tm)
        .expect("bounds computation should succeed");
    assert_eq!(again, interval);
    assert_eq!(prop.stats().bounds_computed, before);
}

#[test]
fn test_compute_bounds_reports_missing_term() {
    let tm = TermManager::new();
    let mut prop = BvBoundsPropagation::new();
    let bogus = TermId::from(u32::MAX);
    assert!(prop.compute_bounds(bogus, &tm).is_err());
}

#[test]
fn test_type_aliases() {
    let _: BoundsPropagationTactic = BvBoundsPropagation::new();
    let _: BoundsStats = BvBoundsStats::default();
    let _: Interval = full_range(8);
    let _: BoundsConfig = BoundsConfig;
}
