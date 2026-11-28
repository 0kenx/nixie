//! `resultant_cache_regressions`: tests for `cad`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn warmed_projection_matches_uncached_serial_and_parallel_results() {
    let p = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    let changed = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 2)])]);
    let q = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-1, &[(1, 1)])]);
    for mccallum in [false, true] {
        for parallel in [false, true] {
            let projection = CadProjection::with_config(mccallum, parallel);
            let mut uncached = CadProjection::with_caching(mccallum, false);
            uncached.parallel = parallel;
            for (left, right, var) in [(&p, &q, 0), (&changed, &q, 0), (&p, &q, 1), (&q, &p, 0)] {
                let input = [left.clone(), right.clone()];
                let got = projection.project(&input, var);
                let expected = uncached.project(&input, var);
                assert_eq!(got.len(), expected.len());
                for polynomial in expected.all() {
                    assert!(
                        got.all().any(|p| p == polynomial),
                        "missing projection factor: {polynomial:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn cache_distinguishes_monomials_with_identical_coefficient_sequences() {
    let projection = CadProjection::new();
    let p = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    let different = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 2)])]);
    let q = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-1, &[(1, 1)])]);
    assert_eq!(
        projection.compute_resultant_cached(&p, &q, 0),
        Polynomial::from_coeffs_int(&[(-2, &[(1, 1)])])
    );
    assert_eq!(
        projection.compute_resultant_cached(&different, &q, 0),
        Polynomial::from_coeffs_int(&[(-1, &[(1, 2)]), (-1, &[(1, 1)])])
    );
}

#[test]
fn cache_retains_the_elimination_variable_and_operand_order() {
    let projection = CadProjection::new();
    let p = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    let q = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-1, &[(1, 1)])]);
    assert_eq!(
        projection.compute_resultant_cached(&p, &q, 0),
        Polynomial::from_coeffs_int(&[(-2, &[(1, 1)])])
    );
    assert_eq!(
        projection.compute_resultant_cached(&p, &q, 1),
        Polynomial::from_coeffs_int(&[(2, &[(0, 1)])])
    );
    assert_eq!(
        projection.compute_resultant_cached(&q, &p, 0),
        Polynomial::from_coeffs_int(&[(2, &[(1, 1)])])
    );
}

#[test]
fn cache_identity_includes_every_coefficient_and_the_ordering() {
    let projection = CadProjection::new();
    let p = Polynomial::from_coeffs_int(&[
        (1, &[(0, 5)]),
        (1, &[(0, 4)]),
        (1, &[(0, 3)]),
        (1, &[(0, 2)]),
        (1, &[(0, 1)]),
        (1, &[]),
    ]);
    let different = p.add(&Polynomial::one());
    let q = Polynomial::from_coeffs_int(&[(1, &[(0, 1)])]);
    assert_eq!(
        projection.compute_resultant_cached(&p, &q, 0),
        Polynomial::from_coeffs_int(&[(-1, &[])])
    );
    assert_eq!(
        projection.compute_resultant_cached(&different, &q, 0),
        Polynomial::from_coeffs_int(&[(-2, &[])])
    );
    let lex = Polynomial::from_terms(p.terms().iter().cloned(), MonomialOrder::Lex);
    assert_ne!(ResultantOperand::of(&p), ResultantOperand::of(&lex));
}
