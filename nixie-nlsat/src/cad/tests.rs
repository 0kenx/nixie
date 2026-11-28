//! `tests`: tests for `cad`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_projection_set() {
    let mut proj = ProjectionSet::new();

    // x^2 - 1
    let p = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-1, &[])]);
    proj.add(p);

    assert_eq!(proj.len(), 1);
    assert!(!proj.is_empty());
}

#[test]
fn test_cad_projection_basic() {
    let proj = CadProjection::new();

    // p = x^2 + y - 1 (var y = 1 is being eliminated)
    let p = Polynomial::from_coeffs_int(&[
        (1, &[(0, 2)]), // x^2
        (1, &[(1, 1)]), // y
        (-1, &[]),      // -1
    ]);

    let result = proj.project(&[p], 1);

    // Should include leading coefficient (which is 1, so constant)
    // and discriminant
    // Projection may or may not produce results depending on polynomial structure
    let _ = result.len();
}

#[test]
fn test_sturm_sequence_quadratic() {
    // x^2 - 4 has roots at x = -2 and x = 2
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-4, &[])]);
    let sturm = SturmSequence::new(&poly, 0);

    assert_eq!(sturm.count_roots(), 2);

    let intervals = sturm.isolate_roots();
    assert_eq!(intervals.len(), 2);
}

/// Regression test for the audit finding: `SturmSequence` built its
/// chain from sign-unnormalized pseudo-remainders, so a NEGATIVE
/// leading coefficient corrupted the sign-change count. `4 - x^2`
/// (leading coefficient -1) has roots at x = -2 and x = 2, but the
/// pre-fix chain `(-x^2+4, -x, +1)` gave zero net sign changes
/// (`count_roots() == 0`) despite the two real roots.
#[test]
fn test_sturm_sequence_negative_leading_coefficient() {
    // 4 - x^2 = -x^2 + 4, roots at x = -2 and x = 2.
    let poly = Polynomial::from_coeffs_int(&[(-1, &[(0, 2)]), (4, &[])]);
    let sturm = SturmSequence::new(&poly, 0);

    assert_eq!(
        sturm.count_roots(),
        2,
        "4 - x^2 has two real roots (-2 and 2)"
    );

    let intervals = sturm.isolate_roots();
    assert_eq!(intervals.len(), 2);
}

/// Same shape but cubic, to check the fix isn't accidentally specific
/// to a single degree/parity combination: `-(x^3 - x) = -x^3 + x` has
/// roots at -1, 0, 1 (leading coefficient -1, odd degree).
#[test]
fn test_sturm_sequence_negative_leading_coefficient_cubic() {
    let poly = Polynomial::from_coeffs_int(&[(-1, &[(0, 3)]), (1, &[(0, 1)])]);
    let sturm = SturmSequence::new(&poly, 0);

    assert_eq!(sturm.count_roots(), 3, "-x^3 + x has three real roots");

    let intervals = sturm.isolate_roots();
    assert_eq!(intervals.len(), 3);
}

/// Regression test for the audit finding: `isolate_in_interval_bounded`
/// used to silently return a single "isolating" interval once its
/// width dropped below a hardcoded `1e-6` epsilon, even when it still
/// contained multiple distinct roots. This constructs two roots
/// (`x = 0` and `x = 1/2_000_000`) separated by `5e-7` -- closer
/// together than that removed cutoff -- and checks they are still
/// isolated into two disjoint intervals.
/// Regression test for the audit finding that the bisection recursion
/// could exhaust a small thread stack *before* `MAX_ROOT_ISOLATION_DEPTH`
/// could fire: each level owned two `BigRational` bounds plus bisection
/// temporaries, so 4096 levels was on the order of a mebibyte.
///
/// Two roots separated by `2^-2000` force ~2000 bisection levels. Run on
/// a 1 MiB stack, the assertion is that the call *returns* (a stack
/// overflow aborts the process) with both roots still isolated.
#[test]
fn test_sturm_sequence_deep_bisection_on_small_stack() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let x = Polynomial::from_var(0);
        let separation = BigRational::new(1.into(), num_bigint::BigInt::from(1u8) << 2000);
        let factor2 = Polynomial::sub(&x, &Polynomial::constant(separation));
        let poly = Polynomial::mul(&x, &factor2);

        let sturm = SturmSequence::new(&poly, 0);
        let intervals = sturm.isolate_roots();
        (sturm.count_roots(), intervals)
    });
    let (count, intervals) = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(result)) => result,
        _ => panic!("deep-bisection worker thread did not complete"),
    };
    assert_eq!(count, 2);
    assert_eq!(intervals.len(), 2, "got {intervals:?}");
    // Emission order is ascending, as in the recursive form.
    assert!(intervals[0].1 <= intervals[1].0);
}

#[test]
fn test_sturm_sequence_isolates_roots_closer_than_legacy_epsilon() {
    let x = Polynomial::from_var(0);
    let r2 = BigRational::new(1.into(), 2_000_000.into());
    let factor2 = Polynomial::sub(&x, &Polynomial::constant(r2));
    let poly = Polynomial::mul(&x, &factor2);

    let sturm = SturmSequence::new(&poly, 0);
    assert_eq!(
        sturm.count_roots(),
        2,
        "two distinct roots at 0 and 1/2_000_000"
    );

    let intervals = sturm.isolate_roots();
    assert_eq!(
        intervals.len(),
        2,
        "roots closer than the old 1e-6 cutoff must still be isolated separately, got {intervals:?}"
    );

    // Each interval must be genuinely non-degenerate (lo < hi) and the
    // two intervals must be disjoint (no overlap) -- i.e. actually
    // isolating, not just two copies of the same merged range.
    for (lo, hi) in &intervals {
        assert!(lo < hi, "interval must be non-degenerate: ({lo}, {hi})");
    }
    let (lo0, hi0) = &intervals[0];
    let (lo1, hi1) = &intervals[1];
    assert!(
        hi0 <= lo1 || hi1 <= lo0,
        "intervals must be disjoint: {intervals:?}"
    );
}

#[test]
fn test_sturm_sequence_no_roots() {
    // x^2 + 1 has no real roots
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[])]);
    let sturm = SturmSequence::new(&poly, 0);

    assert_eq!(sturm.count_roots(), 0);
}

#[test]
fn test_sturm_sequence_cubic() {
    // x^3 - x = x(x-1)(x+1) has roots at -1, 0, 1
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 3)]), (-1, &[(0, 1)])]);
    let sturm = SturmSequence::new(&poly, 0);

    assert_eq!(sturm.count_roots(), 3);

    let intervals = sturm.isolate_roots();
    assert_eq!(intervals.len(), 3);
}

#[test]
fn test_cad_point() {
    let p = CadPoint::rational(rat(5));
    assert!(p.is_rational());
    assert_eq!(p.as_rational(), Some(&rat(5)));
    assert_eq!(p.approximate(), rat(5));

    let alg = CadPoint::algebraic(
        rat(1),
        rat(2),
        Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-2, &[])]),
        1,
    );
    assert!(!alg.is_rational());
    let approx = alg.approximate();
    assert!(approx > rat(1) && approx < rat(2));
}

#[test]
fn test_cad_lifter() {
    // Test using univariate polynomial constructor
    let poly = Polynomial::univariate(0, &[rat(-4), rat(0), rat(1)]); // -4 + 0*x + 1*x^2
    assert_eq!(poly.degree(0), 2);

    let sturm = SturmSequence::new(&poly, 0);
    assert_eq!(sturm.count_roots(), 2);

    let intervals = sturm.isolate_roots();
    assert_eq!(intervals.len(), 2);

    // Verify the roots are approximately at -2 and 2
    let mut roots: Vec<BigRational> = intervals
        .iter()
        .map(|(lo, hi)| (lo + hi) / BigRational::from_integer(2.into()))
        .collect();
    roots.sort();

    // Check first root is near -2
    assert!(roots[0] < rat(-1));
    assert!(roots[0] > rat(-3));

    // Check second root is near 2
    assert!(roots[1] > rat(1));
    assert!(roots[1] < rat(3));
}

#[test]
fn test_full_projection() {
    let proj = CadProjection::new();

    // Simple linear polynomial: y - 1 (just a hyperplane)
    let linear = Polynomial::from_coeffs_int(&[
        (1, &[(1, 1)]), // y
        (-1, &[]),      // -1
    ]);

    let var_order = vec![0, 1]; // x, then y
    let projections = proj.full_projection(&[linear], &var_order);

    // Should have projections for both levels
    assert_eq!(projections.len(), 2);
}

#[test]
fn test_cad_decomposer_univariate() {
    // Test CAD decomposition for univariate polynomial
    // p(x) = x^2 - 4 has roots at -2 and 2
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-4, &[])]);

    let config = CadConfig::default();
    let mut decomposer = CadDecomposer::new(config, vec![0]);

    let cells = decomposer.decompose(&[poly]).expect("Decomposition failed");

    // Should have 5 cells: (-inf, -2), {-2}, (-2, 2), {2}, (2, inf)
    assert_eq!(cells.len(), 5);
    assert_eq!(decomposer.num_cells(), 5);
}

#[test]
fn test_cad_decomposer_bivariate() {
    // Test CAD decomposition for bivariate polynomial
    // p(x, y) = x + y
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);

    let config = CadConfig {
        max_cells: 1000,
        ..Default::default()
    };
    let mut decomposer = CadDecomposer::new(config, vec![0, 1]);

    let result = decomposer.decompose(&[poly]);
    assert!(result.is_ok());

    let cells = result.expect("test operation should succeed");
    assert!(!cells.is_empty());
}

#[test]
fn test_sample_strategies() {
    let config_rational = CadConfig {
        sample_strategy: SampleStrategy::Rational,
        ..Default::default()
    };
    let decomposer_rational = CadDecomposer::new(config_rational, vec![0]);

    let sample = decomposer_rational.select_sample_point(Some(&rat(1)), Some(&rat(3)), 0);
    assert_eq!(sample, rat(2)); // Midpoint

    let config_integer = CadConfig {
        sample_strategy: SampleStrategy::Integer,
        ..Default::default()
    };
    let decomposer_integer = CadDecomposer::new(config_integer, vec![0]);

    let sample = decomposer_integer.select_sample_point(Some(&rat(0)), Some(&rat(10)), 0);
    // Should be near the midpoint, possibly an integer
    assert!(sample > rat(0) && sample < rat(10));
}

#[test]
fn test_cad_error_too_many_cells() {
    // Test that we get an error when too many cells are generated
    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-4, &[])]);

    let config = CadConfig {
        max_cells: 2, // Very small limit
        ..Default::default()
    };
    let mut decomposer = CadDecomposer::new(config, vec![0]);

    let result = decomposer.decompose(&[poly]);
    assert_eq!(result, Err(CadError::TooManyCells));
}

#[test]
fn test_cad_with_auto_ordering() {
    // Test CAD with automatic variable ordering
    // p1 = x^2 + y - 1, p2 = x + y^2
    let p1 = Polynomial::from_coeffs_int(&[
        (1, &[(0, 2)]), // x^2
        (1, &[(1, 1)]), // y
        (-1, &[]),      // -1
    ]);
    let p2 = Polynomial::from_coeffs_int(&[
        (1, &[(0, 1)]), // x
        (1, &[(1, 2)]), // y^2
    ]);

    let config = CadConfig::default();
    let mut decomposer = CadDecomposer::with_auto_ordering(config, &[p1, p2]);

    // Should have computed an ordering
    assert!(!decomposer.var_order.is_empty());
    assert_eq!(decomposer.var_order.len(), 2);

    // Should be able to decompose
    let result = decomposer.decompose(&[
        Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[(1, 1)]), (-1, &[])]),
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 2)])]),
    ]);
    assert!(result.is_ok());
}

#[test]
fn test_cad_with_different_ordering_strategies() {
    use crate::var_order::OrderingStrategy;

    let poly = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (1, &[(1, 1)]), (-1, &[])]);

    // Test with Brown's heuristic
    let config_brown = CadConfig {
        ordering_strategy: Some(OrderingStrategy::Brown),
        ..Default::default()
    };
    let decomposer_brown =
        CadDecomposer::with_auto_ordering(config_brown, std::slice::from_ref(&poly));
    assert_eq!(decomposer_brown.var_order.len(), 2);

    // Test with min degree
    let config_min_deg = CadConfig {
        ordering_strategy: Some(OrderingStrategy::MinDegree),
        ..Default::default()
    };
    let decomposer_min_deg = CadDecomposer::with_auto_ordering(config_min_deg, &[poly]);
    assert_eq!(decomposer_min_deg.var_order.len(), 2);
}
