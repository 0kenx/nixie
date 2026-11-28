//! `tests`: tests for `cad_algebraic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(num_bigint::BigInt::from(n))
}

/// x^2 - 2: roots ±√2 are irrational, so they must be represented as exact
/// algebraic points, and a polynomial vanishing there must report sign 0.
#[test]
fn irrational_root_is_algebraic_and_sign_at_root_is_zero() {
    // x^2 - 2
    let p = Polynomial::univariate(0, &[rat(-2), rat(0), rat(1)]);
    let roots = isolate_root_samples(std::slice::from_ref(&p), 0);
    assert_eq!(roots.len(), 2, "x^2 - 2 has two real roots");
    for r in &roots {
        assert!(!r.is_rational(), "±√2 are irrational");
        // The defining polynomial vanishes at its own root.
        assert_eq!(
            r.to_point().sign_of(&p, 0),
            0,
            "x^2 - 2 must be exactly zero at ±√2 (not a spurious midpoint sign)"
        );
    }
}

/// The midpoint of the isolating interval of √2 is NOT a root: substituting
/// it gives a non-zero sign, which is exactly the unsoundness this fixes.
#[test]
fn midpoint_substitution_would_be_nonzero() {
    let p = Polynomial::univariate(0, &[rat(-2), rat(0), rat(1)]); // x^2 - 2
    let roots = isolate_root_samples(std::slice::from_ref(&p), 0);
    let positive_root = roots
        .iter()
        .find(|r| r.to_point().approximate() > rat(0))
        .expect("√2 present");
    let midpoint = (&positive_root.lo + &positive_root.hi) / rat(2);
    // The midpoint is a rational approximation, not the root.
    assert_ne!(
        sign_at_rational(&p, 0, &midpoint),
        0,
        "the rational midpoint of √2's interval is not a root of x^2 - 2"
    );
}

/// A different polynomial's sign at √2: q(x) = x - 1 is positive at √2 ≈ 1.41.
#[test]
fn sign_of_other_polynomial_at_algebraic_root() {
    let p = Polynomial::univariate(0, &[rat(-2), rat(0), rat(1)]); // x^2 - 2
    let q = Polynomial::univariate(0, &[rat(-1), rat(1)]); // x - 1
    let roots = isolate_root_samples(&[p], 0);
    let positive_root = roots
        .iter()
        .find(|r| r.to_point().approximate() > rat(0))
        .expect("√2 present");
    assert_eq!(
        positive_root.to_point().sign_of(&q, 0),
        1,
        "x - 1 is positive at √2"
    );

    let q2 = Polynomial::univariate(0, &[rat(-2), rat(1)]); // x - 2
    assert_eq!(
        positive_root.to_point().sign_of(&q2, 0),
        -1,
        "x - 2 is negative at √2 (< 2)"
    );
}

/// Rational roots (x^2 - 4 → ±2) stay rational and open samples fall
/// strictly between the roots.
#[test]
fn rational_roots_and_open_samples() {
    let p = Polynomial::univariate(0, &[rat(-4), rat(0), rat(1)]); // x^2 - 4
    let roots = isolate_root_samples(&[p], 0);
    assert_eq!(roots.len(), 2);
    assert!(roots.iter().all(|r| r.is_rational()));
    assert_eq!(roots[0].lo, rat(-2));
    assert_eq!(roots[1].lo, rat(2));

    let between = open_sample(Some(&roots[0]), Some(&roots[1]));
    assert!(between > rat(-2) && between < rat(2));
    let before = open_sample(None, Some(&roots[0]));
    assert!(before < rat(-2));
    let after = open_sample(Some(&roots[1]), None);
    assert!(after > rat(2));
}

/// Regression: an irrational root's wide bracket can end exactly where a
/// rational root sits (`−√2` isolated by `[-3, 0]`, next to the root `0`).
/// If merely-touching brackets were accepted as "disjoint", the open cell
/// between them would be sampled *at* the shared endpoint – i.e. at the
/// root – leaving that cell with no representative at all. A caller
/// enumerating one point per cell would then miss every solution in
/// `(−√2, 0)` and wrongly report the constraint set empty.
#[test]
fn consecutive_brackets_are_strictly_separated_and_open_samples_land_inside() {
    // x * (x^2 - 2): roots -√2, 0, √2.
    let p = Polynomial::univariate(0, &[rat(0), rat(-2), rat(0), rat(1)]);
    let roots = isolate_root_samples(std::slice::from_ref(&p), 0);
    assert_eq!(roots.len(), 3, "roots are -√2, 0, √2");

    for pair in roots.windows(2) {
        assert!(
            pair[0].hi < pair[1].lo,
            "brackets [{}, {}] and [{}, {}] must be strictly separated",
            pair[0].lo,
            pair[0].hi,
            pair[1].lo,
            pair[1].hi
        );
        let between = open_sample(Some(&pair[0]), Some(&pair[1]));
        assert!(
            between > pair[0].hi && between < pair[1].lo,
            "{between} must sit strictly inside the gap"
        );
        // The strongest statement: the open sample is not a root of `p`.
        assert_ne!(
            sign_at_rational(&p, 0, &between),
            0,
            "{between} is an open-cell sample, so p must not vanish there"
        );
    }
}

/// Roots shared by two different polynomials must be deduplicated.
#[test]
fn shared_roots_are_deduplicated() {
    // (x-1) and (x-1)(x+1): the common root x = 1 must appear once.
    let p1 = Polynomial::univariate(0, &[rat(-1), rat(1)]); // x - 1
    let p2 = Polynomial::univariate(0, &[rat(-1), rat(0), rat(1)]); // x^2 - 1
    let roots = isolate_root_samples(&[p1, p2], 0);
    // Distinct roots: {-1, 1}. x = 1 comes from both and must not double.
    assert_eq!(roots.len(), 2, "shared root x=1 deduplicated → {{-1, 1}}");
}
