//! `tests`: tests for `grobner`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::polynomial::VarPower;

fn ctx() -> FieldCtx {
    FieldCtx::new(BigUint::from(97u32)).expect("97 is prime")
}

fn mono(vars: &[(u32, u32)]) -> Monomial {
    Monomial::from_powers(vars.iter().map(|&(v, p)| (v, p)))
}

fn poly(f: &FieldCtx, terms: &[(i64, &[(u32, u32)])]) -> MPoly {
    let mut p = MPoly::zero();
    for &(v, m) in terms {
        p.add_term(f, mono(m), &f.from_bigint(&num_bigint::BigInt::from(v)));
    }
    p
}

fn basis_of(f: &FieldCtx, inputs: &[MPoly]) -> GrobnerBasis {
    let mut budget = GrobnerBudget::new(1 << 24);
    grobner_basis(f, inputs, &mut budget).expect("budget is generous")
}

#[test]
fn every_cofactor_certificate_verifies() {
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-1, &[(1, 1)])]), // x² - y
        poly(&f, &[(1, &[(1, 2)]), (-1, &[])]),       // y² - 1
    ];
    let g = basis_of(&f, &inputs);
    assert!(!g.basis.is_empty());
    for tp in &g.basis {
        assert!(
            tp.verify(&f, &inputs),
            "cofactor identity must hold for every basis element"
        );
    }
}

#[test]
fn inputs_reduce_to_zero_modulo_basis() {
    // The basis generates the same ideal: every input reduces to 0.
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-2, &[(0, 1)]), (1, &[])]), // (x-1)²
        poly(&f, &[(1, &[(0, 3)]), (-1, &[])]),                 // x³ - 1
    ];
    let g = basis_of(&f, &inputs);
    for input in &inputs {
        assert_eq!(reduces_to_nonzero_constant(&f, input, &g), Some(false));
        let mut budget = GrobnerBudget::new(1 << 24);
        let nf = normal_form(&f, input, &g, &mut budget).expect("budget");
        assert!(
            nf.is_zero(),
            "input must reduce to 0, got non-zero remainder"
        );
    }
}

#[test]
fn unsat_system_yields_constant_one_with_certificate() {
    // x² = 1 ∧ x = 0 is unsatisfiable: 1 ∈ I.
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-1, &[])]), // x² - 1
        poly(&f, &[(1, &[(0, 1)])]),            // x
    ];
    let g = basis_of(&f, &inputs);
    assert!(g.contains_nonzero_constant());
    let witness = g.constant_witness().expect("witness exists");
    // The certificate: Σ cᵢ fᵢ = the constant (a nonzero one).
    assert!(witness.verify(&f, &inputs));
    assert!(witness.poly.is_nonzero_constant());
}

#[test]
fn sat_system_has_no_constant_in_basis() {
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-1, &[])]), // x² - 1
    ];
    let g = basis_of(&f, &inputs);
    assert!(!g.contains_nonzero_constant());
}

#[test]
fn zero_dimensionality_detection() {
    let f = ctx();
    // ⟨y - x², y - 1⟩ is zero-dimensional (one point).
    let inputs = vec![
        poly(&f, &[(-1, &[(0, 2)]), (1, &[(1, 1)])]),
        poly(&f, &[(1, &[(1, 1)]), (-1, &[])]),
    ];
    let g = basis_of(&f, &inputs);
    assert!(g.is_zero_dimensional(&[0, 1]));
    // ⟨y - x²⟩ alone is positive-dimensional (a parabola).
    let g2 = basis_of(&f, &[inputs[0].clone()]);
    assert!(!g2.is_zero_dimensional(&[0, 1]));
}

#[test]
fn linear_univariates_give_the_point() {
    // ⟨x - 3, y - 5⟩: the point (3, 5).
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 1)]), (-3, &[])]),
        poly(&f, &[(1, &[(1, 1)]), (-5, &[])]),
    ];
    let g = basis_of(&f, &inputs);
    let mut points = g.linear_univariates(&f);
    points.sort_by_key(|(v, _)| *v);
    assert_eq!(points.len(), 2);
    assert_eq!(points[0].0, 0);
    assert_eq!(f.to_biguint(&points[0].1.clone()), BigUint::from(3u8));
    assert_eq!(points[1].0, 1);
    assert_eq!(f.to_biguint(&points[1].1.clone()), BigUint::from(5u8));
}

#[test]
fn minimal_polynomial_of_a_variable() {
    // ⟨x² - 4⟩ over F_97: minpoly of x is x² - 4.
    let f = ctx();
    let inputs = vec![poly(&f, &[(1, &[(0, 2)]), (-4, &[])])];
    let g = basis_of(&f, &inputs);
    let mut budget = GrobnerBudget::new(1 << 24);
    let minpoly = minimal_polynomial(&f, &g, 0, &[0], &mut budget).expect("minpoly exists");
    // Evaluate x² - 4 at a root and vice versa: the minpoly must
    // divide x² - 4 (they are equal up to monic).
    let x2m4 = super::super::uni_poly::UniPoly::from_coeffs(vec![
        f.from_bigint(&num_bigint::BigInt::from(-4)),
        f.zero(),
        f.one(),
    ]);
    let (_, rem) = x2m4.divrem(&f, &minpoly).expect("minpoly nonzero");
    assert!(rem.is_zero(), "x²-4 must be divisible by the minpoly");
    assert_eq!(minpoly.degree(), Some(2));
}

#[test]
fn minimal_polynomial_of_zero_dimensional_point() {
    // ⟨x - 3⟩: minpoly of x is x - 3.
    let f = ctx();
    let inputs = vec![poly(&f, &[(1, &[(0, 1)]), (-3, &[])])];
    let g = basis_of(&f, &inputs);
    let mut budget = GrobnerBudget::new(1 << 24);
    let minpoly = minimal_polynomial(&f, &g, 0, &[0], &mut budget).expect("minpoly");
    assert_eq!(minpoly.degree(), Some(1));
    let root = f.neg(&minpoly.coeffs()[0].clone());
    assert_eq!(f.to_biguint(&root), BigUint::from(3u8));
}

#[test]
fn budget_exhaustion_is_an_error_not_a_wrong_basis() {
    let f = ctx();
    // A system whose first S-pair is kept (shared variable, no third
    // element): with a zero budget the very first charge must fire.
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-1, &[])]),
        poly(&f, &[(1, &[(0, 1)])]),
    ];
    let mut tiny = GrobnerBudget::new(0);
    let verdict = grobner_basis(&f, &inputs, &mut tiny);
    assert!(
        matches!(verdict, Err(GrobnerError::Budget)),
        "a cut-off computation must report Budget, not return a basis"
    );
}

#[test]
fn determinism_repeat_computations_agree() {
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 2)]), (-1, &[(1, 1)])]),
        poly(&f, &[(1, &[(1, 2)]), (-1, &[])]),
        poly(&f, &[(1, &[(0, 1), (2, 1)]), (-6, &[])]),
    ];
    let a = basis_of(&f, &inputs);
    let b = basis_of(&f, &inputs);
    assert_eq!(a.basis.len(), b.basis.len());
    for (x, y) in a.basis.iter().zip(b.basis.iter()) {
        assert_eq!(x.poly, y.poly, "identical inputs give identical bases");
    }
}

#[test]
fn standard_monomials_of_a_point_ideal() {
    // ⟨x - 3, y - 5⟩: quotient dimension 1, standard monomials {1}.
    let f = ctx();
    let inputs = vec![
        poly(&f, &[(1, &[(0, 1)]), (-3, &[])]),
        poly(&f, &[(1, &[(1, 1)]), (-5, &[])]),
    ];
    let g = basis_of(&f, &inputs);
    let std = standard_monomials(&g, 1024);
    assert_eq!(std, vec![Monomial::unit()]);
}

#[test]
fn standard_monomials_of_x_squared_minus_one() {
    // ⟨x² - 1⟩: standard monomials {1, x}.
    let f = ctx();
    let inputs = vec![poly(&f, &[(1, &[(0, 2)]), (-1, &[])])];
    let g = basis_of(&f, &inputs);
    let std = standard_monomials(&g, 1024);
    assert_eq!(std.len(), 2);
    assert_eq!(std[0], Monomial::unit());
    assert_eq!(std[1], Monomial::from_var_power(0, 1));
}

#[test]
fn varpower_import_is_used() {
    // `VarPower` is exercised through `Monomial::from_powers`; keep a
    // direct pin so the import cannot silently rot.
    let vp = VarPower::new(3, 2);
    let m = Monomial::from_powers(core::iter::once((vp.var, vp.power)));
    assert_eq!(m.degree(3), 2);
}
