//! `tests`: tests for `root_isolation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::{One, Zero};

#[test]
fn test_root_isolator() {
    let precision = BigRational::new(BigInt::from(1), BigInt::from(1000));
    let isolator = RootIsolator::new(precision);

    assert_eq!(isolator.stats.sturm_evaluations, 0);
}

#[test]
fn test_sturm_sequence() {
    let precision = BigRational::new(BigInt::from(1), BigInt::from(100));
    let isolator = RootIsolator::new(precision);

    // f(x) = x^2 - 2
    let poly = vec![
        BigRational::one(),
        BigRational::zero(),
        BigRational::from_integer(BigInt::from(-2)),
    ];

    let sturm = isolator.build_sturm_sequence(&poly);
    assert!(!sturm.is_empty());
}

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

// ========  ========
// `bisect_and_isolate` bisection-depth regression tests (audit: no
// bound at all on the bisection recursion; `nixie-nlsat`'s sibling
// implementation of the same algorithm already carries a 4096-level
// safety net).
// ========  ========

#[test]
fn test_isolate_roots_multiple_roots_via_bisection_behaviour_preserved() {
    // f(x) = x^2 - 2 (descending coeffs), two real roots (+-sqrt(2)):
    // isolate_roots must bisect a wide bracketing interval to separate
    // them. This exact path (num_roots > 1) had no prior test coverage
    // in this file.
    let poly = vec![rat(1), rat(0), rat(-2)];
    let precision = BigRational::new(BigInt::from(1), BigInt::from(1_000_000));
    let mut isolator = RootIsolator::new(precision);

    let intervals = isolator.isolate_roots(&poly, (rat(-10), rat(10)));

    assert_eq!(intervals.len(), 2, "x^2 - 2 has exactly two real roots");
    for iv in &intervals {
        assert!(iv.left <= iv.right);
    }
    assert!(
        intervals[0].right <= intervals[1].left || intervals[1].right <= intervals[0].left,
        "isolating intervals must not overlap: {:?}",
        intervals
    );
    assert!(
        !isolator.stats().incomplete,
        "a normal, well-separated polynomial must never hit the depth cap"
    );
}

#[test]
fn test_isolate_roots_bounded_depth_cap_is_visible_not_silent() {
    // f(x) = x^3 - x = x(x-1)(x+1), three real roots. With a bisection
    // budget too small to separate all three, the search must stop and
    // record `stats.incomplete = true` -- never hang, never fabricate a
    // merged interval that falsely claims to isolate multiple roots.
    let poly = vec![rat(1), rat(0), rat(-1), rat(0)];
    let precision = BigRational::new(BigInt::from(1), BigInt::from(1_000_000));
    let mut isolator = RootIsolator::new(precision);

    let results = isolator.isolate_roots_bounded(&poly, (rat(-10), rat(10)), 1);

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
fn test_isolate_roots_bounded_sufficient_depth_never_marks_incomplete() {
    // The same cubic through the public API (default
    // MAX_ROOT_ISOLATION_DEPTH) must isolate all three roots and never
    // set `incomplete`.
    let poly = vec![rat(1), rat(0), rat(-1), rat(0)];
    let precision = BigRational::new(BigInt::from(1), BigInt::from(1_000_000));
    let mut isolator = RootIsolator::new(precision);

    let intervals = isolator.isolate_roots(&poly, (rat(-10), rat(10)));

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
            // f(x) = x*(x - eps) = x^2 - eps*x (descending coeffs)
            let poly = vec![rat(1), -eps, rat(0)];
            // Precision only bounds the post-isolation refinement step
            // (via `max_iterations`, itself already bounded), not the
            // isolation/bisection search depth being tested here, so a
            // modest value is enough.
            let precision = BigRational::new(BigInt::from(1), BigInt::from(1_000_000));
            let mut isolator = RootIsolator::new(precision);
            let intervals = isolator.isolate_roots(&poly, (rat(-1), rat(1)));
            assert_eq!(intervals.len(), 2);
            assert!(!isolator.stats().incomplete);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep-but-finite bisection must not overflow a 1 MiB stack");
}
