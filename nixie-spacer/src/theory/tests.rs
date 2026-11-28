//! `tests`: tests for `theory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth for the deep-recursion test below.
///
/// The two are scaled together on purpose: what the test actually pins is
/// the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). Natively recursive projection needs far more than
/// that per frame and still overflows, so the regression keeps every bit
/// of its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and` flattens its arguments, so a chain built with
/// `acc = mk_and([acc, atom])` is quadratic, and 50_000 levels cost tens
/// of GB of live terms. Never raise `DEEP_DEPTH` without raising
/// `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_theory_integration_creation() {
    let theory = TheoryIntegration::new();
    let _ = theory; // Just check it compiles
}

#[test]
fn test_is_linear_arithmetic() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);

    assert!(TheoryIntegration::is_linear_arithmetic(x, &manager));

    let y = manager.mk_var("y", manager.sorts.real_sort);
    assert!(TheoryIntegration::is_linear_arithmetic(y, &manager));

    let b = manager.mk_var("b", manager.sorts.bool_sort);
    assert!(!TheoryIntegration::is_linear_arithmetic(b, &manager));
}

#[test]
fn test_project_variables() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let formula = manager.mk_eq(x, zero);

    let projected = TheoryIntegration::project_variables(formula, &[x], &mut manager);
    assert_eq!(projected, formula); // Placeholder returns formula as-is
}

#[test]
fn test_theory_generalize() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let cube = [x];

    let generalized = TheoryIntegration::theory_generalize(&cube, &mut manager);
    assert_eq!(generalized.len(), 1);
    assert_eq!(generalized[0], x);
}

// ========  ========
// Regression tests for the `sweep-backend-misc` triage sweep.
// ========  ========

/// `theory_generalize` used to rewrite `x < b` to `x <= b` (dropping
/// the `-1` its own comment claimed to apply), for every sort
/// including Real. This verifies the Int case now produces the truly
/// equivalent `x <= b - 1`.
#[test]
fn test_theory_generalize_int_lt_becomes_le_b_minus_one() {
    use nixie_core::TermKind;

    let mut manager = TermManager::new();
    let x = manager.mk_var("gen_int_x", manager.sorts.int_sort);
    let ten = manager.mk_int(10);
    let lt = manager.mk_lt(x, ten);

    let generalized = TheoryIntegration::theory_generalize(&[lt], &mut manager);
    assert_eq!(generalized.len(), 1);

    let one = manager.mk_int(1);
    let expected_rhs = manager.mk_sub(ten, one);
    let expected = manager.mk_le(x, expected_rhs);
    assert_eq!(
        generalized[0], expected,
        "x < 10 (Int) must generalize to exactly x <= 10 - 1, not x <= 10"
    );

    let result_kind = manager
        .get(generalized[0])
        .expect("term exists")
        .kind
        .clone();
    assert!(
        matches!(result_kind, TermKind::Le(a, b) if a == x && b == expected_rhs),
        "unexpected structure: {result_kind:?}"
    );
}

/// Dual check for `>`: `x > b` must become `x >= b + 1` for Int, not
/// the bare (weaker, off-by-one) `x >= b`.
#[test]
fn test_theory_generalize_int_gt_becomes_ge_b_plus_one() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("gen_int_x2", manager.sorts.int_sort);
    let ten = manager.mk_int(10);
    let gt = manager.mk_gt(x, ten);

    let generalized = TheoryIntegration::theory_generalize(&[gt], &mut manager);
    assert_eq!(generalized.len(), 1);

    let one = manager.mk_int(1);
    let expected_rhs = manager.mk_add([ten, one]);
    let expected = manager.mk_ge(x, expected_rhs);
    assert_eq!(
        generalized[0], expected,
        "x > 10 (Int) must generalize to exactly x >= 10 + 1, not x >= 10"
    );
}

/// For non-integer sorts (Real is dense: there is no exact non-strict
/// equivalent to a strict inequality), the strict literal must be
/// left unchanged rather than fabricate an incorrect `x <= b` that
/// admits `x = b`.
#[test]
fn test_theory_generalize_real_lt_left_unchanged() {
    use num_rational::Rational64;

    let mut manager = TermManager::new();
    let x = manager.mk_var("gen_real_x", manager.sorts.real_sort);
    let ten_half = manager.mk_real(Rational64::new(21, 2));
    let lt = manager.mk_lt(x, ten_half);

    let generalized = TheoryIntegration::theory_generalize(&[lt], &mut manager);
    assert_eq!(generalized.len(), 1);
    assert_eq!(
        generalized[0], lt,
        "a Real strict inequality has no exact non-strict equivalent \
             and must be left unchanged, not rewritten to an incorrect x <= b"
    );
}

/// `project_variables` used to recurse through `Not` by projecting
/// the inner formula (an over-approximation, `arg => psi(arg)`) and
/// then negating the result -- which produces `¬psi(arg) => ¬arg`,
/// an UNDER-approximation of `¬arg`, not the over-approximation this
/// function's whole contract promises. Verify a `Not`-wrapped
/// formula whose inner conjunction mixes a kept and a dropped
/// variable is over-approximated soundly: since the whole `¬(x=0 ∧
/// y=0)` mentions the dropped variable `y`, the only sound result
/// (given this function's atomic-fallback strategy) is `true`, never
/// a term that excludes states satisfying the original formula.
#[test]
fn test_project_variables_not_is_sound_over_approximation() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("proj_not_x", manager.sorts.int_sort);
    let y = manager.mk_var("proj_not_y", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let x_eq_0 = manager.mk_eq(x, zero);
    let y_eq_0 = manager.mk_eq(y, zero);
    let conj = manager.mk_and([x_eq_0, y_eq_0]);
    let formula = manager.mk_not(conj);

    // Old (buggy) behavior would recurse into `project_variables(x=0
    // ∧ y=0)`, which drops the `y=0` conjunct (since `y` is not
    // kept) yielding `x=0`, then negate it to `¬(x=0)` -- but `¬(x=0
    // ∧ y=0)` does NOT imply `¬(x=0)` (e.g. x=0, y=1 satisfies the
    // former and violates the latter), so that would be unsound.
    let projected = TheoryIntegration::project_variables(formula, &[x], &mut manager);

    let unsound_result = manager.mk_not(x_eq_0);
    assert_ne!(
        projected, unsound_result,
        "must not produce the unsound ¬(x=0) via naive Not-recursion"
    );
    assert_eq!(
        projected,
        manager.mk_true(),
        "the whole ¬(x=0 ∧ y=0) mentions the dropped variable y, so \
             the only sound projection is `true`"
    );
}

/// Double negation must simplify soundly rather than trigger the
/// same under-approximation bug one level deeper.
#[test]
fn test_project_variables_double_negation_sound() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("proj_dneg_x", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let x_eq_0 = manager.mk_eq(x, zero);
    let not_x_eq_0 = manager.mk_not(x_eq_0);
    let not_not = manager.mk_not(not_x_eq_0);

    let projected = TheoryIntegration::project_variables(not_not, &[x], &mut manager);
    assert_eq!(
        projected, x_eq_0,
        "¬¬(x=0) over only kept variables must simplify exactly to x=0"
    );
}

/// Deeply nested conjunction/negation must not overflow: this used to be
/// mutual recursion between `project_variables` and `project_not`.
#[test]
fn project_variables_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let zero = manager.mk_int(0);
            let mut formula = manager.mk_ge(x, zero);
            for i in 0..DEEP_DEPTH {
                let v = manager.mk_var(&format!("v{i}"), int_sort);
                let atom = manager.mk_ge(v, zero);
                formula = manager.mk_and([formula, atom]);
            }
            let projected = TheoryIntegration::project_variables(formula, &[x], &mut manager);
            assert!(
                manager.get(projected).is_some(),
                "deep projection must return a term"
            );
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep project_variables must return");
}

/// `uses_only_vars` must be exact rather than answering "no" for every
/// operator outside a short enumeration.
#[test]
fn uses_only_vars_accepts_unenumerated_operators() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let cond = manager.mk_var("c", bool_sort);
    // `Ite(c, x, y)` mentions exactly {c, x, y}.
    let ite = manager.mk_ite(cond, x, y);
    assert!(
        TheoryIntegration::uses_only_vars(ite, &[cond, x, y], &manager),
        "an Ite over kept variables uses only kept variables"
    );
    assert!(
        !TheoryIntegration::uses_only_vars(ite, &[cond, x], &manager),
        "dropping `y` from the kept set must make the answer `false`"
    );
}

/// `is_ground_constraint` must recognise a variable-free term regardless
/// of which operators build it, and reject one containing a variable.
#[test]
fn is_ground_constraint_is_exact() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let sum = manager.mk_add([one, two]);
    let ground = manager.mk_le(sum, two);
    assert!(TheoryIntegration::is_ground_constraint(ground, &manager));

    let x = manager.mk_var("x", int_sort);
    let non_ground = manager.mk_le(x, two);
    assert!(!TheoryIntegration::is_ground_constraint(
        non_ground, &manager
    ));
}

/// `uses_vars` finds an occurrence under an operator the old walk had no
/// arm for, and reports absence correctly.
#[test]
fn uses_vars_sees_through_ite() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let cond = manager.mk_var("c", bool_sort);
    let ite = manager.mk_ite(cond, x, y);
    assert!(TheoryIntegration::uses_vars(ite, &[y], &manager));
    let z = manager.mk_var("z", int_sort);
    assert!(!TheoryIntegration::uses_vars(ite, &[z], &manager));
}
