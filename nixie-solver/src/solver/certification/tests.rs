//! `tests`: tests for `certification`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn certified_solver() -> Solver {
    Solver::with_config(super::super::types::SolverConfig::balanced().certified())
}

#[test]
fn falsified_candidate_model_fails_closed() {
    let mut manager = TermManager::new();
    let a = manager.mk_var("a", manager.sorts.bool_sort);
    let false_term = manager.mk_false();
    let mut solver = certified_solver();
    solver.assert(a, &mut manager);
    let mut wrong_model = Model::new();
    wrong_model.set(a, false_term);
    solver.outcome.model = Some(wrong_model);

    assert_eq!(
        solver.certify_result(SolverResult::Sat, &mut manager),
        SolverResult::Unknown
    );
    assert!(
        solver
            .certification_failure()
            .is_some_and(|reason| reason.contains("falsifies"))
    );
    assert!(solver.model().is_none());
}

#[test]
fn sat_certificate_uses_untouched_assertion_not_preprocessed_copy() {
    let mut manager = TermManager::new();
    let a = manager.mk_var("a", manager.sorts.bool_sort);
    let false_term = manager.mk_false();
    let true_term = manager.mk_true();
    let mut solver = certified_solver();
    solver.assert(a, &mut manager);

    // Simulate an unsound preprocessing rewrite.  The independent ledger
    // must still contain `a`, so a model that only satisfies the corrupted
    // search assertion is rejected.
    solver.asserted.assertions[0] = true_term;
    let mut wrong_model = Model::new();
    wrong_model.set(a, false_term);
    solver.outcome.model = Some(wrong_model);

    assert_eq!(
        solver.certify_result(SolverResult::Sat, &mut manager),
        SolverResult::Unknown
    );
    assert!(
        solver
            .certification_failure()
            .is_some_and(|reason| reason.contains("falsifies"))
    );
}

#[test]
fn false_unsat_candidate_fails_closed() {
    let mut manager = TermManager::new();
    let a = manager.mk_var("a", manager.sorts.bool_sort);
    let mut solver = certified_solver();
    solver.assert(a, &mut manager);

    assert_eq!(
        solver.certify_result(SolverResult::Unsat, &mut manager),
        SolverResult::Unknown
    );
    assert!(
        solver
            .certification_failure()
            .is_some_and(|reason| reason.contains("consistent"))
    );
}

#[test]
fn unsat_certificate_uses_untouched_assertion_not_preprocessed_copy() {
    let mut manager = TermManager::new();
    let a = manager.mk_var("a", manager.sorts.bool_sort);
    let not_a = manager.mk_not(a);
    let corrupted = manager.mk_and([a, not_a]);
    let mut solver = certified_solver();
    solver.assert(a, &mut manager);

    // A contradiction manufactured by a buggy preprocessing pass must not
    // become the LRAT checker's original formula.
    solver.asserted.assertions[0] = corrupted;

    assert_eq!(
        solver.certify_result(SolverResult::Unsat, &mut manager),
        SolverResult::Unknown
    );
    assert!(
        solver
            .certification_failure()
            .is_some_and(|reason| reason.contains("consistent"))
    );
}

fn check_boolean_truth_case(
    manager: &mut TermManager,
    variables: &[(TermId, bool)],
    formula: TermId,
    expected: bool,
) {
    let mut contradictory = Vec::with_capacity(variables.len() + 1);
    for &(variable, value) in variables {
        contradictory.push(if value {
            variable
        } else {
            manager.mk_not(variable)
        });
    }
    contradictory.push(if expected {
        manager.mk_not(formula)
    } else {
        formula
    });

    let mut checker = BooleanLratChecker::new();
    checker
        .assert_all(&contradictory, manager)
        .expect("truth-table case should be in the Boolean fragment");
    checker
        .verify_unsat(&contradictory, manager)
        .expect("opposite of the truth-table value must have an LRAT refutation");

    let mut consistent = Vec::with_capacity(variables.len() + 1);
    for &(variable, value) in variables {
        consistent.push(if value {
            variable
        } else {
            manager.mk_not(variable)
        });
    }
    consistent.push(if expected {
        formula
    } else {
        manager.mk_not(formula)
    });
    let mut checker = BooleanLratChecker::new();
    checker
        .assert_all(&consistent, manager)
        .expect("truth-table case should be in the Boolean fragment");
    assert!(
        checker
            .verify_unsat(&consistent, manager)
            .is_err_and(|reason| reason.contains("consistent")),
        "the consistent truth-table row must remain unrefuted"
    );
}

#[test]
fn boolean_certificate_encoder_matches_truth_tables() {
    let mut manager = TermManager::new();
    let a = manager.mk_var("a", manager.sorts.bool_sort);
    let b = manager.mk_var("b", manager.sorts.bool_sort);
    let c = manager.mk_var("c", manager.sorts.bool_sort);
    let and = manager.mk_and([a, b]);
    let or = manager.mk_or([a, b]);
    let xor = manager.mk_xor(a, b);
    let implies = manager.mk_implies(a, b);
    let eq = manager.mk_eq(a, b);
    let ite = manager.mk_ite(c, a, b);

    for lhs in [false, true] {
        for rhs in [false, true] {
            let values = [(a, lhs), (b, rhs)];
            check_boolean_truth_case(&mut manager, &values, and, lhs && rhs);
            check_boolean_truth_case(&mut manager, &values, or, lhs || rhs);
            check_boolean_truth_case(&mut manager, &values, xor, lhs != rhs);
            check_boolean_truth_case(&mut manager, &values, implies, !lhs || rhs);
            check_boolean_truth_case(&mut manager, &values, eq, lhs == rhs);
            for condition in [false, true] {
                check_boolean_truth_case(
                    &mut manager,
                    &[(a, lhs), (b, rhs), (c, condition)],
                    ite,
                    if condition { lhs } else { rhs },
                );
            }
        }
    }
}

/// A reason a gate of `check` recorded stands outside certified mode:
/// `certify_result` used to clear `certification_failure` before it looked at
/// the mode, so the default configuration reported every such `unknown` as
/// `(:reason-unknown incomplete)`.
#[test]
fn a_recorded_reason_stands_outside_certified_mode() {
    let mut manager = TermManager::new();
    let mut solver = Solver::new();
    assert_ne!(
        solver.config.certification_mode,
        CertificationMode::Certified
    );
    solver.outcome.certification_failure = Some("unverified function interpretation".into());
    assert_eq!(
        solver.certify_result(SolverResult::Unknown, &mut manager),
        SolverResult::Unknown
    );
    assert_eq!(
        solver.certification_failure(),
        Some("unverified function interpretation")
    );
}

/// A conflict only the theory sees is certified through its Farkas
/// certificate at the public gate: over the integers, where the strict bound
/// tightens by one, and over the reals, where its strictness is carried.
#[test]
fn a_theory_conflict_of_linear_arithmetic_certifies_unsat() {
    let mut manager = TermManager::new();
    let one_int = manager.mk_int(1);
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let x_gt = manager.mk_gt(x, one_int);
    let x_lt = manager.mk_lt(x, one_int);
    let one_real = manager.mk_real(num_rational::Rational64::from_integer(1));
    let r = manager.mk_var("r", manager.sorts.real_sort);
    let r_gt = manager.mk_gt(r, one_real);
    let r_lt = manager.mk_lt(r, one_real);
    for (above, below) in [(x_gt, x_lt), (r_gt, r_lt)] {
        let mut solver = certified_solver();
        solver.assert(above, &mut manager);
        solver.assert(below, &mut manager);
        assert_eq!(
            solver.certify_result(SolverResult::Unsat, &mut manager),
            SolverResult::Unsat
        );
        assert!(solver.certification_failure().is_none());
    }
}

/// An integer-only conflict – feasible over the rationals, so no Farkas
/// certificate – is certified through cuts: the gate's search derives them,
/// `farkas::verify` rounds and sums them, and the verdict is `unsat`.
#[test]
fn an_integer_only_conflict_of_linear_arithmetic_certifies_by_cuts() {
    let mut manager = TermManager::new();
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let z = manager.mk_var("z", manager.sorts.int_sort);
    let two_y = manager.mk_mul([two, y]);
    let two_y_plus_one = manager.mk_add([two_y, one]);
    let two_z = manager.mk_mul([two, z]);
    let mut solver = certified_solver();
    solver.assert(manager.mk_eq(x, two_y_plus_one), &mut manager);
    solver.assert(manager.mk_eq(x, two_z), &mut manager);
    assert_eq!(
        solver.certify_result(SolverResult::Unsat, &mut manager),
        SolverResult::Unsat
    );
    assert!(solver.certification_failure().is_none());
}

/// Still outside the gate: `mod` is not a linear atom, and no certificate of
/// this form exists for it – `unknown`, with the reason recorded.
#[test]
fn a_conflict_of_mod_atoms_stays_unknown() {
    let mut manager = TermManager::new();
    let zero = manager.mk_int(0);
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let x_mod_two = manager.mk_mod(x, two);
    let mut solver = certified_solver();
    solver.assert(manager.mk_eq(x_mod_two, one), &mut manager);
    solver.assert(manager.mk_eq(x_mod_two, zero), &mut manager);
    assert_eq!(
        solver.certify_result(SolverResult::Unsat, &mut manager),
        SolverResult::Unknown
    );
    assert!(
        solver
            .certification_failure()
            .is_some_and(|reason| reason.contains("consistent"))
    );
}
