//! `tests`: tests for `resultant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_computer_creation() {
    let computer = ResultantComputer::default_config();
    assert_eq!(computer.stats().resultants_computed, 0);
}

#[test]
fn test_constant_resultant() {
    let mut computer = ResultantComputer::default_config();

    let var = 0;
    let p = Polynomial::constant(BigRational::from_integer(2.into()));
    let q = Polynomial::constant(BigRational::from_integer(3.into()));

    let res = computer.resultant(&p, &q, var);

    // Resultant of two constants is 1
    assert!(res.is_one());
}

#[test]
fn test_discriminant_linear() {
    let mut computer = ResultantComputer::default_config();

    let var = 0;
    // p = x - 1 (degree 1)
    let p = Polynomial::linear(&[(BigRational::one(), var)], -BigRational::one());

    let _disc = computer.discriminant(&p, var);

    // Discriminant of linear polynomial is 1
    assert_eq!(computer.stats().discriminants_computed, 1);
}

#[test]
fn test_have_common_root() {
    let mut computer = ResultantComputer::default_config();

    let var = 0;
    let p = Polynomial::from_var(var); // x
    let q = Polynomial::from_var(var); // x

    // Same polynomial - definitely have common roots
    assert!(computer.have_common_root(&p, &q, var));
}

#[test]
fn test_stats() {
    let mut computer = ResultantComputer::default_config();

    let var = 0;
    let p = Polynomial::one();
    let q = Polynomial::one();

    computer.resultant(&p, &q, var);

    assert_eq!(computer.stats().resultants_computed, 1);
}

/// Verify that `ResultantMethod::Sylvester` follows the Sylvester matrix
/// code path and returns the correct value.
///
/// `Res(x - 2, x - 3)` is the resultant of two linear polynomials with
/// roots 2 and 3.  By definition `Res(x-a, x-b) = b - a`, so the answer
/// is `3 - 2 = 1`; the sign convention used here (Sylvester determinant
/// with p-rows first) gives `-1`.  Either way the result must be a
/// non-zero constant.
#[test]
fn test_resultant_sylvester_linear() {
    let cfg = ResultantConfig {
        method: ResultantMethod::Sylvester,
        ..Default::default()
    };
    let mut computer = ResultantComputer::new(cfg);

    let var: Var = 0;
    // p = x - 2
    let p = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(2.into()),
    );
    // q = x - 3
    let q = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(3.into()),
    );

    let res = computer.resultant(&p, &q, var);

    // Must be a non-zero constant.
    assert!(
        res.is_constant(),
        "resultant of two linears must be constant; got {res:?}"
    );
    assert!(
        !res.is_zero(),
        "resultant of coprime linears must be non-zero"
    );
    // Sylvester matrix (p-rows first, then q-rows; coeff index 0 = constant):
    //   Row 0 (p, r=0):  col 0 = coeff_p[0] = -2,  col 1 = coeff_p[1] = 1
    //   Row 1 (q, r=0):  col 0 = coeff_q[0] = -3,  col 1 = coeff_q[1] = 1
    //   det = (-2)(1) - (1)(-3) = -2 + 3 = 1
    let val = res.constant_value();
    assert_eq!(
        val,
        BigRational::from_integer(1.into()),
        "Res(x-2, x-3) via Sylvester should be 1, got {val}"
    );
    assert_eq!(computer.stats().sylvester_determinants, 1);
}

/// `Res(x² - 5, x² - 2)` should equal 9 (confirmed by SymPy).
#[test]
fn test_resultant_sylvester_quadratics() {
    let cfg = ResultantConfig {
        method: ResultantMethod::Sylvester,
        ..Default::default()
    };
    let mut computer = ResultantComputer::new(cfg);

    let var: Var = 0;
    // p = x^2 - 5
    let p = Polynomial::univariate(
        var,
        &[
            -BigRational::from_integer(5.into()),
            BigRational::zero(),
            BigRational::one(),
        ],
    );
    // q = x^2 - 2
    let q = Polynomial::univariate(
        var,
        &[
            -BigRational::from_integer(2.into()),
            BigRational::zero(),
            BigRational::one(),
        ],
    );

    let res = computer.resultant(&p, &q, var);

    assert!(
        res.is_constant(),
        "resultant of two quadratics (same var) must be constant; got {res:?}"
    );
    let val = res.constant_value();
    assert_eq!(
        val,
        BigRational::from_integer(9.into()),
        "Res(x^2-5, x^2-2) should be 9, got {val}"
    );
}

// ======== Regression tests for MATH-3 ========

#[test]
fn test_default_resultant_method_is_sylvester() {
    // Regression test for MATH-3: the default method used to be
    // `Subresultant`, which returned outright wrong (non-zero,
    // var-containing) results for polynomials sharing a root. The
    // default must be the proven-exact `Sylvester` method.
    assert_eq!(
        ResultantConfig::default().method,
        ResultantMethod::Sylvester
    );
}

/// `Res(x^2 - 1, x - 1, x)` must be exactly 0: the two polynomials
/// share the root `x = 1`. This is the concrete counterexample from
/// MATH-3 -- the old `resultant_subresultant` returned `x - 1` (a
/// non-zero polynomial that still contains the elimination variable,
/// which cannot be a valid resultant at all).
#[test]
fn test_resultant_shared_root_is_zero_default_method() {
    let mut computer = ResultantComputer::default_config();
    let var: Var = 0;

    // p = x^2 - 1
    let p = Polynomial::univariate(
        var,
        &[-BigRational::one(), BigRational::zero(), BigRational::one()],
    );
    // q = x - 1
    let q = Polynomial::linear(&[(BigRational::one(), var)], -BigRational::one());

    let res = computer.resultant(&p, &q, var);
    assert!(res.is_zero(), "Res(x^2-1, x-1) must be 0, got {res:?}");
}

#[test]
fn test_resultant_subresultant_shared_root_is_zero() {
    // Same as above but forcing the (now-fixed) Subresultant method
    // explicitly, since it is the one MATH-3 flagged as broken.
    let cfg = ResultantConfig {
        method: ResultantMethod::Subresultant,
        ..Default::default()
    };
    let mut computer = ResultantComputer::new(cfg);
    let var: Var = 0;

    let p = Polynomial::univariate(
        var,
        &[-BigRational::one(), BigRational::zero(), BigRational::one()],
    ); // x^2 - 1
    let q = Polynomial::linear(&[(BigRational::one(), var)], -BigRational::one()); // x - 1

    let res = computer.resultant(&p, &q, var);
    assert!(
        res.is_zero(),
        "Subresultant method: Res(x^2-1, x-1) must be 0, got {res:?}"
    );
}

#[test]
fn test_resultant_subresultant_coprime_is_nonzero_constant() {
    // p, q coprime (no shared root): the subresultant path must still
    // report a non-zero constant (exact magnitude/sign is not
    // guaranteed to match Sylvester -- see the method's docs -- but it
    // must correctly detect "no common root").
    let cfg = ResultantConfig {
        method: ResultantMethod::Subresultant,
        ..Default::default()
    };
    let mut computer = ResultantComputer::new(cfg);
    let var: Var = 0;

    // p = x - 2, q = x - 3 (roots 2 and 3, coprime).
    let p = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(2.into()),
    );
    let q = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(3.into()),
    );

    let res = computer.resultant(&p, &q, var);
    assert!(res.is_constant());
    assert!(
        !res.is_zero(),
        "coprime linears must have non-zero resultant"
    );
}

#[test]
fn test_have_common_root_detects_shared_root_via_resultant() {
    // Regression test for MATH-3: `have_common_root` delegates to
    // `resultant()`, whose default method used to silently return a
    // wrong non-zero value for polynomials sharing a root, so this
    // reported `false` for `(x^2-1, x-1)` even though `x=1` is a
    // shared root. Uses two *distinct* (non-identical) polynomials so
    // the `p == q` fast path in `have_common_root` is not what makes
    // this pass.
    let mut computer = ResultantComputer::default_config();
    let var: Var = 0;

    let p = Polynomial::univariate(
        var,
        &[-BigRational::one(), BigRational::zero(), BigRational::one()],
    ); // x^2 - 1
    let q = Polynomial::linear(&[(BigRational::one(), var)], -BigRational::one()); // x - 1
    assert_ne!(p, q);

    assert!(
        computer.have_common_root(&p, &q, var),
        "x^2-1 and x-1 share the root x=1"
    );
}

#[test]
fn test_have_common_root_false_for_coprime_polynomials() {
    let mut computer = ResultantComputer::default_config();
    let var: Var = 0;

    let p = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(2.into()),
    ); // x - 2
    let q = Polynomial::linear(
        &[(BigRational::one(), var)],
        -BigRational::from_integer(3.into()),
    ); // x - 3

    assert!(!computer.have_common_root(&p, &q, var));
}
