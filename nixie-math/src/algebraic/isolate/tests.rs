//! `tests`: tests for `isolate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from(BigInt::from(n))
}

#[test]
fn test_isolator_creation() {
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);

    let isolator = RootIsolator::default_config(poly);
    assert_eq!(isolator.stats().roots_isolated, 0);
}

#[test]
fn test_root_bounds() {
    let poly = Polynomial::new(vec![rat(-6), rat(5), rat(1)]); // x^2 + 5x - 6

    let isolator = RootIsolator::default_config(poly);
    let (lower, upper) = isolator.root_bounds();

    // Roots are -6 and 1, so bounds should contain both
    assert!(lower < rat(-6));
    assert!(upper > rat(1));
}

#[test]
fn test_isolate_linear() {
    let poly = Polynomial::new(vec![rat(-5), rat(1)]); // x - 5

    let mut isolator = RootIsolator::default_config(poly);
    let intervals = isolator.isolate_roots();

    assert_eq!(intervals.len(), 1);
    assert!(intervals[0].lower <= rat(5));
    assert!(intervals[0].upper >= rat(5));
}

#[test]
fn test_refine_bisection() {
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]); // x^2 - 2

    let mut isolator = RootIsolator::default_config(poly);

    let interval = IsolatingInterval::new(rat(1), rat(2), -1, 1);

    let refined = isolator.refine_interval(&interval, IntervalRefinement::Bisection);

    assert!(refined.width() < interval.width());
}

#[test]
fn test_stats() {
    let poly = Polynomial::new(vec![rat(-5), rat(1)]);

    let mut isolator = RootIsolator::default_config(poly);
    isolator.isolate_roots();

    assert!(isolator.stats().roots_isolated > 0);
    assert!(isolator.stats().sign_evaluations > 0);
}

// ========  ========
// `isolate_in_interval` bisection-depth regression tests (audit: no
// bound at all on the bisection recursion; `nixie-nlsat`'s sibling
// implementation of the same algorithm already carries a 4096-level
// safety net).
// ========  ========

#[test]
fn test_isolate_roots_multiple_roots_via_bisection_behaviour_preserved() {
    // x^2 - 2 has two real roots (±sqrt(2)); the Cauchy bound brackets
    // both in one interval, so isolate_roots must bisect to separate
    // them. This exact path (isolate_in_interval's num_roots > 1
    // branch) had no prior test coverage in this file.
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    let mut isolator = RootIsolator::default_config(poly);
    let intervals = isolator.isolate_roots();

    assert_eq!(intervals.len(), 2, "x^2 - 2 has exactly two real roots");
    assert!(intervals[0].lower <= intervals[0].upper);
    assert!(intervals[1].lower <= intervals[1].upper);
    // The two isolating intervals must be disjoint (one entirely below
    // the other), in either order.
    assert!(
        intervals[0].upper <= intervals[1].lower || intervals[1].upper <= intervals[0].lower,
        "isolating intervals must not overlap: {:?}",
        intervals
    );
    assert!(
        !isolator.stats().incomplete,
        "a normal, well-separated polynomial must never hit the depth cap"
    );
    assert_eq!(isolator.stats().roots_isolated, 2);
}

#[test]
fn test_isolate_in_interval_bounded_depth_cap_is_visible_not_silent() {
    // x^3 - x = x(x-1)(x+1) has three real roots. With a bisection
    // budget too small to separate all three, the search must stop and
    // record `stats.incomplete = true` -- never hang, never fabricate a
    // merged interval that falsely claims to isolate multiple roots.
    let poly = Polynomial::new(vec![rat(0), rat(-1), rat(0), rat(1)]);
    let mut isolator = RootIsolator::default_config(poly);
    let (lower, upper) = isolator.root_bounds();

    let results = isolator.isolate_in_interval_bounded(lower, upper, 1);

    assert!(
        isolator.stats().incomplete,
        "an insufficient depth budget must be recorded as incomplete"
    );
    assert!(
        results.len() < 3,
        "a truncated search must not fabricate all three roots, got {results:?}"
    );
}

#[test]
fn test_isolate_in_interval_bounded_sufficient_depth_never_marks_incomplete() {
    // The same cubic with a depth budget known to be sufficient (the
    // default MAX_ROOT_ISOLATION_DEPTH) must isolate all three roots
    // and never set `incomplete`.
    let poly = Polynomial::new(vec![rat(0), rat(-1), rat(0), rat(1)]);
    let mut isolator = RootIsolator::default_config(poly);
    let intervals = isolator.isolate_roots();

    assert_eq!(intervals.len(), 3);
    assert!(!isolator.stats().incomplete);
}

#[test]
fn test_isolate_roots_deep_bisection_small_stack() {
    // Two real roots 2^-2000 apart force many bisection levels (well
    // under MAX_ROOT_ISOLATION_DEPTH, so this is a *deep-but-finite*
    // case, not the depth-cap path) from inside a thread with a
    // deliberately small (1 MiB) stack. A stack overflow aborts the
    // whole process, so "the thread returned at all" is itself part of
    // the assertion.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut den = BigInt::from(1u32);
            for _ in 0..2000 {
                den *= 2;
            }
            let eps = BigRational::new(BigInt::from(1), den);
            // p(x) = x*(x - eps) = x^2 - eps*x
            let poly = Polynomial::new(vec![rat(0), -eps, rat(1)]);
            let mut isolator = RootIsolator::default_config(poly);
            let intervals = isolator.isolate_roots();
            assert_eq!(intervals.len(), 2);
            assert!(!isolator.stats().incomplete);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep-but-finite bisection must not overflow a 1 MiB stack");
}
