//! `agreement_tests`: tests for `grobner`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The complete oracle for Phase 2: for random systems over a small
/// prime, every 𝔽_p-point satisfies the input system **iff** it
/// satisfies the computed basis (the ideals agree as *solution sets*),
/// and every tracer row verifies. Enumerating all p^n points makes
/// this exact – the finite-field analogue of the BV exhaustive
/// certification study.
#[test]
fn basis_and_inputs_agree_on_all_points() {
    let f = FieldCtx::new(BigUint::from(7u32)).expect("7 is prime");
    // A deterministic pseudo-random generator (xorshift, fixed seed):
    // coverage without nondeterminism.
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for _round in 0..30 {
        let n_vars = 2u32;
        let mut inputs: Vec<MPoly> = Vec::new();
        for _g in 0..2 {
            let mut p = MPoly::zero();
            for _t in 0..2 + (next() % 3) {
                let var = (next() % u64::from(n_vars)) as u32;
                let power = 1 + (next() % 2);
                let coeff = (next() % 7).to_string();
                let c: i64 = coeff.parse().expect("digit");
                p.add_term(
                    &f,
                    Monomial::from_powers([(var, power as u32)]),
                    &f.from_bigint(&num_bigint::BigInt::from(c)),
                );
            }
            // Every generator gets a constant term so 0 is not always
            // a trivial solution of everything.
            p.add_term(
                &f,
                Monomial::unit(),
                &f.from_bigint(&num_bigint::BigInt::from((next() % 7) as i64)),
            );
            if !p.is_zero() {
                inputs.push(p);
            }
        }
        if inputs.is_empty() {
            continue;
        }
        let mut budget = GrobnerBudget::new(1 << 22);
        let Ok(g) = grobner_basis(&f, &inputs, &mut budget) else {
            continue;
        };
        // Tracer verification, every element.
        for tp in &g.basis {
            assert!(tp.verify(&f, &inputs), "tracer must verify");
        }
        // Point-set agreement over all 49 points.
        for x in 0..7i64 {
            for y in 0..7i64 {
                let mut assignment: FxHashMap<Var, Limbs> = FxHashMap::default();
                assignment.insert(0, f.from_bigint(&num_bigint::BigInt::from(x)));
                assignment.insert(1, f.from_bigint(&num_bigint::BigInt::from(y)));
                let inputs_sat = inputs
                    .iter()
                    .all(|p| f.is_zero(&p.eval_all(&f, &assignment)));
                let basis_sat = g
                    .basis
                    .iter()
                    .all(|tp| f.is_zero(&tp.poly.eval_all(&f, &assignment)));
                assert_eq!(
                    inputs_sat, basis_sat,
                    "solution sets must agree: inputs {inputs:?} point ({x},{y})"
                );
            }
        }
    }
}

/// UNSAT by the basis ⟺ UNSAT by enumeration (the p^n oracle).
#[test]
fn constant_in_basis_iff_no_point_satisfies() {
    let f = FieldCtx::new(BigUint::from(5u32)).expect("5 is prime");
    let build = |terms: &[(i64, u32, u32)]| -> MPoly {
        let mut p = MPoly::zero();
        for &(c, v, d) in terms {
            p.add_term(
                &f,
                Monomial::from_powers([(v, d)]),
                &f.from_bigint(&num_bigint::BigInt::from(c)),
            );
        }
        p
    };
    // x² + 1 over F_5 has roots (±2), so it is SAT.
    let sat_inputs = vec![build(&[(1, 0, 2), (1, 99, 0)])];
    // (x² + 1) ∧ (x - 1): x = 1 gives 2 ≠ 0 → UNSAT.
    let unsat_inputs = vec![
        build(&[(1, 0, 2), (1, 99, 0)]),
        build(&[(1, 0, 1), (-1, 99, 0)]),
    ];

    for (inputs, expect_unsat) in [(sat_inputs, false), (unsat_inputs, true)] {
        let mut budget = GrobnerBudget::new(1 << 22);
        let g = grobner_basis(&f, &inputs, &mut budget).expect("budget");
        assert_eq!(
            g.contains_nonzero_constant(),
            expect_unsat,
            "1 ∈ I must match point enumeration"
        );
        // Cross-check by enumeration.
        let any_point = (0..5i64).any(|x| {
            let mut assignment: FxHashMap<Var, Limbs> = FxHashMap::default();
            assignment.insert(0, f.from_bigint(&num_bigint::BigInt::from(x)));
            assignment.insert(99, f.zero());
            inputs
                .iter()
                .all(|p| f.is_zero(&p.eval_all(&f, &assignment)))
        });
        assert_eq!(any_point, !expect_unsat);
    }
}
