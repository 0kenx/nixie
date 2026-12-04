//! The linear core's row combinations are sparse (issue #103): a row holds
//! one entry per generator it still combines, where a dense vector over the
//! whole input list was an allocation per generator per row – the memory of
//! a large linear system over a finite field – and the all-linear path
//! builds no cofactor expressions it would discard.  The verdicts,
//! certificates and models are the linear core's; these pins hold them on
//! the shapes the change touches.

use nixie_core::ast::{TermId, TermManager};
use nixie_core::sort::SortKind;
use nixie_core::sort::field::FieldId;
use nixie_theories::ff_theory::{FfOutcome, check_conjunction, validate_model};
use num_bigint::BigUint;

fn field(manager: &mut TermManager, p: u32) -> FieldId {
    let sort = manager
        .sorts
        .finite_field(BigUint::from(p))
        .expect("a prime modulus");
    match manager.sorts.get(sort).map(|s| s.kind.clone()) {
        Some(SortKind::FiniteField(id)) => id,
        _ => panic!("field sort"),
    }
}

/// The issue's reproducer: `n` fresh pairs `(xᵢ, yᵢ)` with `xᵢ + yᵢ = 1`
/// over 𝔽₂₅₇ – disjoint rows, each combination one entry throughout –
/// decided `sat` with every published value validated, at a size the dense
/// vectors made a 420 MiB peak.
#[test]
fn disjoint_rows_decide_with_validated_points_at_scale() {
    for n in [64usize, 1_024, 4_096] {
        let mut manager = TermManager::new();
        let f = field(&mut manager, 257);
        let sort = manager
            .sorts
            .find_finite_field(&BigUint::from(257u32))
            .expect("field");
        let one = manager.mk_ff_const(f, 1u64.into()).expect("constant");
        let mut assertions = Vec::with_capacity(n);
        for i in 0..n {
            let x = manager.mk_var(&format!("x{i}"), sort);
            let y = manager.mk_var(&format!("y{i}"), sort);
            let sum = manager.mk_ff_add([x, y]).expect("field terms");
            assertions.push(manager.mk_eq(sum, one));
        }
        let FfOutcome::Model(model) = check_conjunction(&manager, f, &assertions, 1 << 26) else {
            panic!("n = {n}: not a model")
        };
        validate_model(&manager, f, &assertions, &model).unwrap_or_else(|e| panic!("n = {n}: {e}"));
    }
}

/// Dependent inconsistent rows: a contradiction that appears only in a row
/// combining several others, with the inputs reordered and a nonlinear
/// generator placed before the linear ones (the certificate's cofactors
/// index the input list, not the linear subsequence).  Each system is the
/// certified `unsat`, and the certificate re-verifies against the
/// assertions in their given order.
#[test]
fn dependent_inconsistent_rows_certify_in_any_order() {
    // Over 𝔽₂₅₇: x₀ = 1, x₁ = 1, x₂ = 1, x₀ + x₁ = 2 (dependent, holds),
    // x₀ + x₁ + x₂ = 3 (holds), x₀ − x₁ = 1 (contradicts x₀ = x₁ = 1).
    let rows: [&[(usize, u64)]; 6] = [
        &[(0, 1)],
        &[(1, 1)],
        &[(2, 1)],
        &[(0, 1), (1, 1)],
        &[(0, 1), (1, 1), (2, 1)],
        &[(0, 1), (1, 256)],
    ];
    let constants = [1u64, 1, 1, 2, 3, 1];
    let permutations: [&[usize]; 4] = [
        &[0, 1, 2, 3, 4, 5],
        &[5, 4, 3, 2, 1, 0],
        &[3, 0, 5, 1, 4, 2],
        &[2, 5, 0, 4, 1, 3],
    ];
    for (with_nonlinear, order) in [(false, 0usize), (true, 1), (true, 2), (true, 3)] {
        let mut manager = TermManager::new();
        let f = field(&mut manager, 257);
        let sort = manager
            .sorts
            .find_finite_field(&BigUint::from(257u32))
            .expect("field");
        let vars: Vec<TermId> = (0..3)
            .map(|i| manager.mk_var(&format!("x{i}"), sort))
            .collect();
        let mut assertions = Vec::new();
        // A nonlinear generator that holds (z² = z at z = 1): the linear
        // generators follow it, so the certificate's unit indices must be
        // the TRUE input positions.
        if with_nonlinear {
            let z = manager.mk_var("z", sort);
            let square = manager.mk_ff_mul([z, z]).expect("field terms");
            assertions.push(manager.mk_eq(square, z));
        }
        for &r in permutations[order] {
            let parts: Vec<TermId> = rows[r]
                .iter()
                .filter(|(_, c)| *c != 0)
                .map(|&(i, c)| {
                    if c == 1 {
                        vars[i]
                    } else {
                        let coefficient = manager.mk_ff_const(f, c.into()).expect("constant");
                        manager
                            .mk_ff_mul([coefficient, vars[i]])
                            .expect("field terms")
                    }
                })
                .collect();
            let sum = if parts.len() == 1 {
                parts[0]
            } else {
                manager.mk_ff_add(parts).expect("field terms")
            };
            let rhs = manager
                .mk_ff_const(f, constants[r].into())
                .expect("constant");
            assertions.push(manager.mk_eq(sum, rhs));
        }
        let FfOutcome::Unsat(core) = check_conjunction(&manager, f, &assertions, 1 << 24) else {
            panic!("nonlinear = {with_nonlinear}, order = {order}: not unsat")
        };
        let certificate = core
            .certificate
            .expect("a dependent row's refutation is certified");
        assert!(
            certificate.verify(&manager, &assertions),
            "nonlinear = {with_nonlinear}, order = {order}: the certificate does not re-verify"
        );
    }
}
