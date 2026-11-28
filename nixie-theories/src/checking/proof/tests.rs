//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Three distinct uninterpreted integer constants a, b, c for equality
/// reasoning, returned alongside the manager that owns them.
fn abc() -> (TermManager, TermId, TermId, TermId) {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let a = m.mk_var("a", int);
    let b = m.mk_var("b", int);
    let c = m.mk_var("c", int);
    (m, a, b, c)
}

#[test]
fn test_proof_step_creation() {
    let t1 = TermId::from(1u32);
    let step = ProofStep::new(0, ProofStepKind::Axiom, vec![Literal::pos(t1)]);
    assert_eq!(step.id, 0);
    assert_eq!(step.clause.len(), 1);
    assert!(step.antecedents.is_empty());
}

#[test]
fn test_proof_step_with_antecedents() {
    let t1 = TermId::from(1u32);
    let step = ProofStep::with_antecedents(
        2,
        ProofStepKind::TheoryLemma("arith".to_string()),
        vec![Literal::pos(t1)],
        vec![0, 1],
    );
    assert_eq!(step.id, 2);
    assert_eq!(step.antecedents, vec![0, 1]);
}

#[test]
fn test_proof_checker_creation() {
    let checker = ProofChecker::new();
    assert_eq!(checker.num_steps(), 0);
    assert_eq!(checker.num_validated(), 0);
    assert!(checker.thorough);
}

#[test]
fn test_proof_checker_quick() {
    let checker = ProofChecker::quick();
    assert!(!checker.thorough);
}

#[test]
fn test_add_and_validate_axiom() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);

    let step = ProofStep::new(0, ProofStepKind::Axiom, vec![Literal::pos(t1)]);
    checker.add_step(step);

    let result = checker.validate_step(0, &mut m);
    assert!(result.is_valid());
    assert_eq!(checker.num_validated(), 1);
}

#[test]
fn test_validate_unknown_step() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let result = checker.validate_step(999, &mut m);
    assert!(result.is_invalid());
}

#[test]
fn test_contradiction_step() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let step = ProofStep::new(0, ProofStepKind::Contradiction, vec![]);
    checker.add_step(step);

    let result = checker.validate_step(0, &mut m);
    assert!(result.is_valid());
}

#[test]
fn test_invalid_contradiction() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    let step = ProofStep::new(0, ProofStepKind::Contradiction, vec![Literal::pos(t1)]);
    checker.add_step(step);

    let result = checker.validate_step(0, &mut m);
    assert!(result.is_invalid());
}

#[test]
fn test_resolution() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    let t3 = TermId::from(3u32);

    // Clause 1: t1 OR t2
    let step1 = ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1), Literal::pos(t2)],
    );

    // Clause 2: NOT t1 OR t3
    let step2 = ProofStep::new(
        1,
        ProofStepKind::Axiom,
        vec![Literal::neg(t1), Literal::pos(t3)],
    );

    // Resolution on t1 should give: t2 OR t3
    let step3 = ProofStep::with_antecedents(
        2,
        ProofStepKind::Resolution {
            pivot: t1,
            clause1: 0,
            clause2: 1,
        },
        vec![Literal::pos(t2), Literal::pos(t3)],
        vec![0, 1],
    );

    checker.add_step(step1);
    checker.add_step(step2);
    checker.add_step(step3);

    let result = checker.validate_step(2, &mut m);
    assert!(result.is_valid());
}

#[test]
fn test_check_proof() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);

    let step1 = ProofStep::new(0, ProofStepKind::Axiom, vec![Literal::pos(t1)]);
    let step2 = ProofStep::with_antecedents(1, ProofStepKind::Contradiction, vec![], vec![0]);

    checker.add_step(step1);
    checker.add_step(step2);

    let result = checker.check_proof(&mut m);
    assert!(result.is_valid());
}

#[test]
fn test_no_contradiction() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);

    let step = ProofStep::new(0, ProofStepKind::Axiom, vec![Literal::pos(t1)]);
    checker.add_step(step);

    let result = checker.check_proof(&mut m);
    assert!(!result.is_valid());
}

#[test]
fn test_reset() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);

    let step = ProofStep::new(0, ProofStepKind::Axiom, vec![Literal::pos(t1)]);
    checker.add_step(step);
    let _ = checker.validate_step(0, &mut m);

    assert_eq!(checker.num_steps(), 1);
    assert_eq!(checker.num_validated(), 1);

    checker.reset();
    assert_eq!(checker.num_steps(), 0);
    assert_eq!(checker.num_validated(), 0);
}

#[test]
fn test_theory_lemma() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::quick();
    let t1 = TermId::from(1u32);

    let step = ProofStep::new(
        0,
        ProofStepKind::TheoryLemma("arith".to_string()),
        vec![Literal::pos(t1)],
    );
    checker.add_step(step);

    let result = checker.validate_step(0, &mut m);
    assert!(result.is_valid());
}

// ========  ========
// Real per-rule verification (equality congruence-closure rules).
// ========  ========

#[test]
fn test_symmetry_valid_and_rejects_bogus_conclusion() {
    let (mut m, a, b, c) = abc();
    let eq_ab = m.mk_eq(a, b);
    let eq_ac = m.mk_eq(a, c);

    // Premise a=b (step 0), symmetric conclusion b=a === a=b (step 1).
    let mut checker = ProofChecker::new();
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_ab)],
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Symmetry(a, b),
        vec![Literal::pos(eq_ab)],
        vec![0],
    ));
    assert!(checker.validate_step(1, &mut m).is_valid());

    // A symmetry step whose conclusion equates the wrong terms is rejected.
    let mut bad = ProofChecker::new();
    bad.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_ab)],
    ));
    bad.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Symmetry(a, b),
        vec![Literal::pos(eq_ac)],
        vec![0],
    ));
    assert!(bad.validate_step(1, &mut m).is_invalid());
}

#[test]
fn test_transitivity_chain_valid_and_rejects_broken_chain() {
    let (mut m, a, b, c) = abc();
    let eq_ab = m.mk_eq(a, b);
    let eq_bc = m.mk_eq(b, c);
    let eq_ac = m.mk_eq(a, c);

    let mut checker = ProofChecker::new();
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_ab)],
    ));
    checker.add_step(ProofStep::new(
        1,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_bc)],
    ));
    checker.add_step(ProofStep::with_antecedents(
        2,
        ProofStepKind::Transitivity(a, b, c),
        vec![Literal::pos(eq_ac)],
        vec![0, 1],
    ));
    assert!(checker.validate_step(2, &mut m).is_valid());

    // Conclusion a=c but premises only give a=b (b=c missing) -> invalid.
    let mut broken = ProofChecker::new();
    broken.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_ab)],
    ));
    broken.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Transitivity(a, b, c),
        vec![Literal::pos(eq_ac)],
        vec![0],
    ));
    assert!(broken.validate_step(1, &mut m).is_invalid());

    // Conclusion does not equate the endpoints a and c -> invalid.
    let mut wrong = ProofChecker::new();
    wrong.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_ab)],
    ));
    wrong.add_step(ProofStep::new(
        1,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_bc)],
    ));
    wrong.add_step(ProofStep::with_antecedents(
        2,
        ProofStepKind::Transitivity(a, b, c),
        vec![Literal::pos(eq_ab)],
        vec![0, 1],
    ));
    assert!(wrong.validate_step(2, &mut m).is_invalid());
}

#[test]
fn test_congruence_valid_and_rejects_missing_premise() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let a1 = m.mk_var("a1", int);
    let a2 = m.mk_var("a2", int);
    let fa1 = m.mk_apply("f", [a1], int);
    let fa2 = m.mk_apply("f", [a2], int);
    let eq_args = m.mk_eq(a1, a2);
    let eq_apps = m.mk_eq(fa1, fa2);

    // With premise a1=a2, congruence f(a1)=f(a2) is valid.
    let mut checker = ProofChecker::new();
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_args)],
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Congruence {
            function: fa1,
            args1: vec![a1],
            args2: vec![a2],
        },
        vec![Literal::pos(eq_apps)],
        vec![0],
    ));
    assert!(checker.validate_step(1, &mut m).is_valid());

    // Without the premise, the differing argument is unjustified -> Unknown.
    let mut checker2 = ProofChecker::new();
    checker2.add_step(ProofStep::new(
        5,
        ProofStepKind::Congruence {
            function: fa1,
            args1: vec![a1],
            args2: vec![a2],
        },
        vec![Literal::pos(eq_apps)],
    ));
    let r = checker2.validate_step(5, &mut m);
    assert!(
        !r.is_valid() && !r.is_invalid(),
        "expected Unknown, got {r:?}"
    );

    // A congruence whose conclusion is not f(_)=f(_) is invalid.
    let mut checker3 = ProofChecker::new();
    checker3.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(eq_args)],
    ));
    checker3.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Congruence {
            function: fa1,
            args1: vec![a1],
            args2: vec![a2],
        },
        vec![Literal::pos(eq_args)],
        vec![0],
    ));
    assert!(checker3.validate_step(1, &mut m).is_invalid());
}

#[test]
fn test_unit_propagation_structural_checks() {
    let mut m = TermManager::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);

    // antecedent (t1 OR t2); propagate t1 -> well-formed but Unknown.
    let mut checker = ProofChecker::new();
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1), Literal::pos(t2)],
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::UnitPropagation {
            unit: Literal::pos(t1),
            antecedent: 0,
        },
        vec![Literal::pos(t1)],
        vec![0],
    ));
    let r = checker.validate_step(1, &mut m);
    assert!(
        !r.is_valid() && !r.is_invalid(),
        "expected Unknown, got {r:?}"
    );

    // Propagated unit absent from the antecedent -> invalid.
    let mut bad = ProofChecker::new();
    bad.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t2)],
    ));
    bad.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::UnitPropagation {
            unit: Literal::pos(t1),
            antecedent: 0,
        },
        vec![Literal::pos(t1)],
        vec![0],
    ));
    assert!(bad.validate_step(1, &mut m).is_invalid());
}

#[test]
fn test_instantiation_and_skolemization_targets() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int);
    // body: p(x)
    let body = m.mk_apply("p", [x], bool_sort);
    let quant = m.mk_forall([("x", int)], body);
    let t = m.mk_var("t", int);
    // instance = body[x := t] = p(t).
    let instance = {
        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        map.insert(x, t);
        m.substitute(body, &map)
    };

    let mut checker = ProofChecker::new();
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Instantiation {
            quantifier: quant,
            substitution: vec![(x, t)],
        },
        vec![Literal::pos(instance)],
    ));
    assert!(checker.validate_step(0, &mut m).is_valid());

    // Instantiation of a non-quantifier target is invalid.
    let mut bad = ProofChecker::new();
    bad.add_step(ProofStep::new(
        0,
        ProofStepKind::Instantiation {
            quantifier: x,
            substitution: vec![(x, t)],
        },
        vec![Literal::pos(instance)],
    ));
    assert!(bad.validate_step(0, &mut m).is_invalid());

    // Skolemization of a non-quantifier target is invalid.
    let mut sk = ProofChecker::new();
    sk.add_step(ProofStep::new(
        0,
        ProofStepKind::Skolemization {
            original: x,
            skolemized: t,
        },
        vec![Literal::pos(t)],
    ));
    assert!(sk.validate_step(0, &mut m).is_invalid());
}

// ========  ========
// `validate_step` cycle-safety regression tests (audit: `validated.insert`
// runs only after antecedents are validated, with no in-progress marker,
// so a cyclic antecedent edge recursed forever).
// ========  ========

#[test]
fn test_validate_step_self_loop_reports_cyclic_invalid_not_a_hang() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    // Step 0 lists itself as its own antecedent.
    checker.add_step(ProofStep::with_antecedents(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![0],
    ));

    let result = checker.validate_step(0, &mut m);
    assert!(
        result.is_invalid(),
        "a step that depends on itself must be rejected, got {result:?}"
    );
    assert_eq!(
        checker.num_validated(),
        0,
        "a step whose own cycle fails validation must not be marked validated"
    );
}

#[test]
fn test_validate_step_mutual_cycle_reports_cyclic_invalid_not_a_hang() {
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    // Step 0 depends on step 1, which depends back on step 0.
    checker.add_step(ProofStep::with_antecedents(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![1],
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Axiom,
        vec![Literal::pos(t2)],
        vec![0],
    ));

    let result = checker.validate_step(0, &mut m);
    assert!(
        result.is_invalid(),
        "a 2-cycle between antecedents must be rejected, got {result:?}"
    );
    assert_eq!(checker.num_validated(), 0);
}

#[test]
fn test_validate_step_antecedent_failure_cascades_without_checking_self() {
    // Pins the exact cascading semantics the iterative rewrite must
    // preserve: when an antecedent fails, the *dependent* step's own
    // check_step must never run (and it must not be marked validated),
    // even though that step's own rule (Axiom) would trivially succeed.
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Contradiction,
        vec![Literal::pos(t1)], // non-empty clause -> Invalid
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![0],
    ));

    let result = checker.validate_step(1, &mut m);
    assert!(result.is_invalid());
    assert_eq!(
        checker.num_validated(),
        0,
        "step 1 must not be validated when its antecedent fails"
    );
}

#[test]
fn test_validate_step_diamond_dependency_shared_antecedent() {
    // A (step 0) is a shared antecedent of B (step 1) and C (step 2);
    // D (step 3) depends on both. Not a cycle -- a DAG -- and must
    // validate cleanly, with every step validated exactly once.
    let mut m = TermManager::new();
    let mut checker = ProofChecker::new();
    let t1 = TermId::from(1u32);
    checker.add_step(ProofStep::new(
        0,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
    ));
    checker.add_step(ProofStep::with_antecedents(
        1,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![0],
    ));
    checker.add_step(ProofStep::with_antecedents(
        2,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![0],
    ));
    checker.add_step(ProofStep::with_antecedents(
        3,
        ProofStepKind::Axiom,
        vec![Literal::pos(t1)],
        vec![1, 2],
    ));

    let result = checker.validate_step(3, &mut m);
    assert!(result.is_valid());
    assert_eq!(checker.num_validated(), 4);
}

#[test]
fn test_validate_step_deep_chain_small_stack() {
    // Build (iteratively) a long chain of steps, each depending on the
    // previous one, and validate the deepest one from inside a thread
    // with a deliberately small (128 KiB) stack. A stack overflow aborts
    // the whole process, so "the thread returned at all" is itself part
    // of the assertion. The stack size and `depth` are scaled together and
    // only their ratio (~21 bytes per level) matters -- never raise one
    // without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut m = TermManager::new();
            let mut checker = ProofChecker::new();
            let t1 = TermId::from(1u32);
            let depth: usize = 6_250;
            checker.add_step(ProofStep::new(
                0,
                ProofStepKind::Axiom,
                vec![Literal::pos(t1)],
            ));
            for i in 1..=depth {
                checker.add_step(ProofStep::with_antecedents(
                    i,
                    ProofStepKind::Axiom,
                    vec![Literal::pos(t1)],
                    vec![i - 1],
                ));
            }
            let result = checker.validate_step(depth, &mut m);
            assert!(result.is_valid());
            assert_eq!(checker.num_validated(), depth + 1);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep but acyclic antecedent chain must not overflow a 128 KiB stack");
}
