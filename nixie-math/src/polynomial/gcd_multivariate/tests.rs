//! `tests`: tests for `gcd_multivariate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;

/// `x` is variable 0, `y` variable 1, `z` variable 2 throughout.
const X: Var = 0;
const Y: Var = 1;
const Z: Var = 2;

fn var(v: Var) -> Polynomial {
    Polynomial::from_var(v)
}

fn int(n: i64) -> Polynomial {
    Polynomial::constant(BigRational::from_integer(BigInt::from(n)))
}

/// Assert that `a` and `b` are associates: each divides the other.
fn assert_associate(a: &Polynomial, b: &Polynomial) {
    assert!(
        exact_division(a, b).is_some() && exact_division(b, a).is_some(),
        "{a:?} and {b:?} are not associates"
    );
}

#[test]
fn test_engine_creation() {
    let engine = MultivariateGcdEngine::default_config();
    assert_eq!(engine.stats().max_depth, 0);
}

#[test]
fn test_gcd_constants() {
    let mut engine = MultivariateGcdEngine::default_config();

    let gcd = engine.gcd(&int(6), &int(9));

    // Over the rationals every nonzero constant is a unit, so the GCD of
    // two constants is 1.
    assert!(gcd.is_one());
    assert!(!engine.stats().incomplete);
}

/// The depth ceiling must be *observable*: when the engine falls back
/// to the trivial divisor `1`, `stats().incomplete` says so. A `1`
/// returned as a genuine GCD and a `1` returned as a give-up were
/// previously indistinguishable.
#[test]
fn test_depth_ceiling_is_reported_in_stats() {
    let config = MultivariateGcdConfig {
        max_recursion_depth: 1,
        ..MultivariateGcdConfig::default()
    };
    let mut engine = MultivariateGcdEngine::new(config);

    // Two variables need one level of variable elimination, which the
    // budget of 1 cannot pay for.
    let p = var(X).mul(&var(Y));
    let q = var(X).mul(&var(Y)).mul(&var(X));

    let gcd = engine.gcd(&p, &q);
    assert!(engine.stats().incomplete);
    // The fallback is still a sound common divisor.
    assert!(!gcd.is_zero());
    assert!(engine.stats().max_depth <= 1);
}

#[test]
fn test_gcd_univariate() {
    let mut engine = MultivariateGcdEngine::default_config();

    // x^2 - 1
    let p = Polynomial::from_coeffs_int(&[(1, &[(X, 2)]), (-1, &[])]);
    // x - 1
    let q = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (-1, &[])]);

    let gcd = engine.gcd(&p, &q);

    assert_associate(&gcd, &q);
    assert!(!engine.stats().incomplete);
}

/// The multivariate engine must agree with the crate's univariate GCD on
/// univariate input.
#[test]
fn test_gcd_agrees_with_univariate_engine() {
    let mut engine = MultivariateGcdEngine::default_config();

    // (x - 1)(x + 1)(x + 2) and (x - 1)(x + 1)(x - 3)
    let x_minus_1 = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (-1, &[])]);
    let x_plus_1 = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (1, &[])]);
    let x_plus_2 = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (2, &[])]);
    let x_minus_3 = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (-3, &[])]);

    let p = x_minus_1.mul(&x_plus_1).mul(&x_plus_2);
    let q = x_minus_1.mul(&x_plus_1).mul(&x_minus_3);

    let gcd = engine.gcd(&p, &q);
    let expected = x_minus_1.mul(&x_plus_1);

    assert_associate(&gcd, &expected);
    assert_associate(&gcd, &p.gcd_univariate(&q));
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_gcd_monomials_shares_single_variable() {
    let mut engine = MultivariateGcdEngine::default_config();

    // gcd(x*y, x*z) = x
    let p = var(X).mul(&var(Y));
    let q = var(X).mul(&var(Z));

    let gcd = engine.gcd(&p, &q);

    assert_eq!(gcd, var(X));
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_gcd_shared_multivariate_factor() {
    let mut engine = MultivariateGcdEngine::default_config();

    // gcd((x + y)^2 * (x - z), (x + y) * x^2) = x + y
    let x_plus_y = var(X).add(&var(Y));
    let x_minus_z = var(X).sub(&var(Z));

    let p = x_plus_y.pow(2).mul(&x_minus_z);
    let q = x_plus_y.mul(&var(X).pow(2));

    let gcd = engine.gcd(&p, &q);

    assert_associate(&gcd, &x_plus_y);
    // Monic normalization pins the exact representative.
    assert_eq!(gcd, x_plus_y);
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_gcd_result_divides_both_inputs() {
    let mut engine = MultivariateGcdEngine::default_config();

    // p = (x*y + z) * (x + 2*y), q = (x*y + z) * (y - z)
    let common = var(X).mul(&var(Y)).add(&var(Z));
    let p = common.mul(&var(X).add(&var(Y).mul(&int(2))));
    let q = common.mul(&var(Y).sub(&var(Z)));

    let gcd = engine.gcd(&p, &q);

    assert!(exact_division(&p, &gcd).is_some(), "gcd must divide p");
    assert!(exact_division(&q, &gcd).is_some(), "gcd must divide q");
    assert_associate(&gcd, &common);
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_gcd_coprime_multivariate_is_a_unit() {
    let mut engine = MultivariateGcdEngine::default_config();

    let p = var(X).add(&var(Y));
    let q = var(X).sub(&var(Y)).add(&int(1));

    let gcd = engine.gcd(&p, &q);

    assert!(gcd.is_one(), "expected a unit GCD, got {gcd:?}");
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_gcd_with_zero_operand() {
    let mut engine = MultivariateGcdEngine::default_config();

    let p = var(X).mul(&var(Y));
    let gcd = engine.gcd(&p, &Polynomial::zero());

    assert_associate(&gcd, &p);
    assert!(
        engine
            .gcd(&Polynomial::zero(), &Polynomial::zero())
            .is_zero()
    );
}

/// The primitive PRS must not depend on `use_primitive_part`: the flag
/// only controls intermediate coefficient growth, never the answer.
#[test]
fn test_gcd_same_without_intermediate_primitive_parts() {
    let config = MultivariateGcdConfig {
        use_primitive_part: false,
        ..MultivariateGcdConfig::default()
    };
    let mut engine = MultivariateGcdEngine::new(config);

    let x_plus_y = var(X).add(&var(Y));
    let p = x_plus_y.pow(2).mul(&var(X).sub(&var(Z)));
    let q = x_plus_y.mul(&var(X).pow(2));

    let gcd = engine.gcd(&p, &q);

    assert_eq!(gcd, x_plus_y);
    assert!(!engine.stats().incomplete);
}

#[test]
fn test_pseudo_remainder_is_not_a_stub() {
    // prem(x^2 + y, x + y, x): lc = 1, so the pseudo-remainder is the
    // true remainder y^2 + y.
    let p = var(X).pow(2).add(&var(Y));
    let q = var(X).add(&var(Y));

    let r = pseudo_remainder(&p, &q, X);

    assert!(!r.is_zero(), "a stub would wrongly return zero here");
    assert_eq!(r.degree(X), 0);
    assert_eq!(r, var(Y).pow(2).add(&var(Y)));
}

#[test]
fn test_pseudo_remainder_identity_holds() {
    // lc(b)^(deg a - deg b + 1) * a = q*b + r, so
    // (lc^k * a - r) must be exactly divisible by b.
    let a = var(X).pow(3).mul(&var(Y)).add(&var(Z));
    let b = var(Y).mul(&var(X).pow(2)).add(&var(X)).add(&int(1));

    let r = pseudo_remainder(&a, &b, X);
    assert!(r.degree(X) < b.degree(X));

    let lc_b = b.leading_coeff_wrt(X);
    let k = a.degree(X) - b.degree(X) + 1;
    let lhs = lc_b.pow(k).mul(&a).sub(&r);

    assert!(
        exact_division(&lhs, &b).is_some(),
        "pseudo-division identity violated"
    );
}

#[test]
fn test_pseudo_remainder_zero_divisor_no_panic() {
    let a = var(X).add(&int(1));
    assert_eq!(pseudo_remainder(&a, &Polynomial::zero(), X), a);
}

#[test]
fn test_exact_division_reports_non_divisibility() {
    // (x + y) does not divide (x + z).
    let p = var(X).add(&var(Z));
    let q = var(X).add(&var(Y));

    assert!(exact_division(&p, &q).is_none());
    // ... and does not divide by zero either.
    assert!(exact_division(&p, &Polynomial::zero()).is_none());
}

#[test]
fn test_exact_division_recovers_the_factor() {
    let a = var(X).mul(&var(Y)).add(&var(Z)).add(&int(3));
    let b = var(X).pow(2).sub(&var(Y).mul(&var(Z)));
    let product = a.mul(&b);

    assert_eq!(exact_division(&product, &b), Some(a.clone()));
    assert_eq!(exact_division(&product, &a), Some(b));
}

#[test]
fn test_var_selection_max_degree() {
    let engine = MultivariateGcdEngine::default_config();

    // x^3 + y^2
    let p = Polynomial::from_coeffs_int(&[(1, &[(X, 3)]), (1, &[(Y, 2)])]);
    // x + y^3
    let q = Polynomial::from_coeffs_int(&[(1, &[(X, 1)]), (1, &[(Y, 3)])]);

    let main_var = engine.select_by_max_degree(&p, &q);

    // Both variables reach degree 3; ties go to the higher index.
    assert_eq!(main_var, Y);
}

#[test]
fn test_extract_coefficients() {
    let engine = MultivariateGcdEngine::default_config();

    // 2*x^2*y + 3*x*y^2
    let p = Polynomial::from_coeffs_int(&[(2, &[(X, 2), (Y, 1)]), (3, &[(X, 1), (Y, 2)])]);

    let coeffs = engine.extract_coefficients(&p, X);

    // Nonzero coefficients for x^1 and x^2, and none of them mention x.
    assert_eq!(coeffs.len(), 2);
    assert!(coeffs.iter().all(|c| c.degree(X) == 0));
}

#[test]
fn test_extract_content_splits_exactly() {
    let mut engine = MultivariateGcdEngine::default_config();

    // p = y*(x^2 + x) viewed in x: content y, primitive x^2 + x.
    let p = var(Y).mul(&var(X).pow(2).add(&var(X)));

    let (content, primitive) = engine.extract_content(&p, X, 0);

    assert_eq!(content, var(Y));
    assert_eq!(content.mul(&primitive), p);
}

#[test]
fn test_normalize_gcd() {
    let engine = MultivariateGcdEngine::default_config();

    // 6*x^2 + 3*x
    let p = Polynomial::from_coeffs_int(&[(6, &[(X, 2)]), (3, &[(X, 1)])]);

    let normalized = engine.normalize_gcd(&p);

    // 6x^2 + 3x divided by its leading coefficient is x^2 + x/2.
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    assert!(normalized.leading_coeff().is_one());
    assert_eq!(normalized, var(X).pow(2).add(&var(X).scale(&half)));
}

#[cfg(feature = "std")]
/// Many-variable input on a small stack: the recursion is bounded by the
/// variable count, so a 90-variable GCD must *return* (that is the
/// proof) on a 1 MiB stack without approaching the depth ceiling.
#[test]
fn test_many_variables_within_ceiling_returns_on_small_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let n: Var = 90;
            let mut p = Polynomial::one();
            for v in 0..n {
                p = p.mul(&Polynomial::from_var(v));
            }

            let mut engine = MultivariateGcdEngine::default_config();
            let gcd = engine.gcd(&p, &p);
            (
                gcd == p,
                engine.stats().incomplete,
                engine.stats().max_depth,
            )
        })
        .expect("failed to spawn worker thread");

    let (matched, incomplete, max_depth) = handle.join().expect("worker thread panicked");
    assert!(matched, "gcd(p, p) must be p");
    assert!(!incomplete);
    assert!(
        max_depth <= 90,
        "depth {max_depth} exceeds the variable count"
    );
}

#[cfg(feature = "std")]
/// Beyond the configured variable budget the engine gives up honestly
/// instead of overflowing the stack or returning a wrong divisor.
#[test]
fn test_more_variables_than_budget_gives_up_honestly() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let n: Var = 150;
            let mut p = Polynomial::one();
            for v in 0..n {
                p = p.mul(&Polynomial::from_var(v));
            }

            let mut engine = MultivariateGcdEngine::default_config();
            let gcd = engine.gcd(&p, &p);
            (
                gcd.is_zero(),
                engine.stats().incomplete,
                engine.stats().max_depth,
            )
        })
        .expect("failed to spawn worker thread");

    let (is_zero, incomplete, max_depth) = handle.join().expect("worker thread panicked");
    assert!(!is_zero, "the fallback divisor must still be nonzero");
    assert!(incomplete, "the give-up must be reported");
    assert_eq!(max_depth, 100);
}
