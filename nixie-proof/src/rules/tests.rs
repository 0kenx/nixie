//! `tests`: tests for `rules`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_literal_creation() {
    let lit = Literal::pos(5);
    assert_eq!(lit.var, 5);
    assert!(lit.sign);

    let neg_lit = Literal::neg(5);
    assert_eq!(neg_lit.var, 5);
    assert!(!neg_lit.sign);
}

#[test]
fn test_literal_negate() {
    let lit = Literal::pos(3);
    let neg = lit.negate();
    assert_eq!(neg.var, 3);
    assert!(!neg.sign);
}

#[test]
fn test_literal_complementary() {
    let lit1 = Literal::pos(5);
    let lit2 = Literal::neg(5);
    assert!(lit1.is_complementary(lit2));
    assert!(lit2.is_complementary(lit1));

    let lit3 = Literal::pos(6);
    assert!(!lit1.is_complementary(lit3));
}

#[test]
fn test_clause_empty() {
    let clause = Clause::empty();
    assert!(clause.is_empty());
    assert!(!clause.is_unit());
}

#[test]
fn test_clause_unit() {
    let clause = Clause::unit(Literal::pos(1));
    assert!(clause.is_unit());
    assert_eq!(clause.unit_literal(), Some(Literal::pos(1)));
}

#[test]
fn test_clause_tautology() {
    let clause = Clause::new(vec![Literal::pos(1), Literal::neg(1)]);
    assert!(clause.is_tautology());

    let non_taut = Clause::new(vec![Literal::pos(1), Literal::pos(2)]);
    assert!(!non_taut.is_tautology());
}

#[test]
fn test_clause_normalize() {
    let mut clause = Clause::new(vec![
        Literal::pos(2),
        Literal::pos(1),
        Literal::pos(2), // duplicate
    ]);

    clause.normalize();
    assert_eq!(clause.literals.len(), 2);
}

#[test]
fn test_resolution_valid() {
    // (p ∨ q) ∧ (¬p ∨ r) ⊢ (q ∨ r)
    let c1 = Clause::new(vec![Literal::pos(1), Literal::pos(2)]); // p ∨ q
    let c2 = Clause::new(vec![Literal::neg(1), Literal::pos(3)]); // ¬p ∨ r
    let result = Clause::new(vec![Literal::pos(2), Literal::pos(3)]); // q ∨ r
    let pivot = Literal::pos(1); // p

    let validation = ResolutionValidator::validate(&c1, &c2, pivot, &result);
    assert!(validation.is_valid());
}

#[test]
fn test_resolution_invalid_pivot() {
    let c1 = Clause::new(vec![Literal::pos(1), Literal::pos(2)]);
    let c2 = Clause::new(vec![Literal::neg(3), Literal::pos(4)]); // Wrong pivot
    let result = Clause::new(vec![Literal::pos(2), Literal::pos(4)]);
    let pivot = Literal::pos(1);

    let validation = ResolutionValidator::validate(&c1, &c2, pivot, &result);
    assert!(!validation.is_valid());
}

#[test]
fn test_unit_propagation_valid() {
    // (p ∨ q ∨ r) with unit ¬p ⊢ (q ∨ r)
    let clause = Clause::new(vec![Literal::pos(1), Literal::pos(2), Literal::pos(3)]);
    let unit = Literal::neg(1);
    let result = Clause::new(vec![Literal::pos(2), Literal::pos(3)]);

    let validation = UnitPropagationValidator::validate(&clause, unit, &result);
    assert!(validation.is_valid());
}

#[test]
fn test_unit_propagation_invalid() {
    let clause = Clause::new(vec![Literal::pos(1), Literal::pos(2)]);
    let unit = Literal::neg(3); // Not in clause
    let result = Clause::new(vec![Literal::pos(1), Literal::pos(2)]);

    let validation = UnitPropagationValidator::validate(&clause, unit, &result);
    assert!(!validation.is_valid());
}

#[test]
fn test_cnf_not_not() {
    let validation = CnfValidator::validate_not_not("¬¬A", "A");
    assert!(validation.is_valid());

    let invalid = CnfValidator::validate_not_not("¬A", "A");
    assert!(!invalid.is_valid());
}

#[test]
fn test_literal_display() {
    assert_eq!(format!("{}", Literal::pos(5)), "5");
    assert_eq!(format!("{}", Literal::neg(5)), "-5");
}

#[test]
fn test_clause_display() {
    let clause = Clause::new(vec![Literal::pos(1), Literal::neg(2), Literal::pos(3)]);
    let display = format!("{}", clause);
    assert!(display.contains("1"));
    assert!(display.contains("-2"));
    assert!(display.contains("3"));
}

// ========  ========
// De Morgan / distributivity: real structural validation
// ========  ========

#[test]
fn test_demorgan_and_valid() {
    let v = CnfValidator::validate_demorgan_and("¬(A ∧ B)", "(¬A ∨ ¬B)");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_demorgan_and_valid_reordered() {
    // ∧/∨ are commutative -- a reordered but equivalent output is still valid.
    let v = CnfValidator::validate_demorgan_and("¬(A ∧ B)", "(¬B ∨ ¬A)");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_demorgan_and_wrong_operator_is_invalid() {
    // Using ∧ instead of ∨ on the output is a real error, not "valid".
    let v = CnfValidator::validate_demorgan_and("¬(A ∧ B)", "(¬A ∧ ¬B)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_demorgan_and_missing_negation_is_invalid() {
    let v = CnfValidator::validate_demorgan_and("¬(A ∧ B)", "(A ∨ ¬B)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_demorgan_and_unparseable_is_unchecked() {
    let v = CnfValidator::validate_demorgan_and("not even close to valid {{{", "???");
    assert!(v.is_unchecked(), "{v:?}");
}

#[test]
fn test_demorgan_or_valid() {
    let v = CnfValidator::validate_demorgan_or("¬(A ∨ B)", "(¬A ∧ ¬B)");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_demorgan_or_invalid() {
    let v = CnfValidator::validate_demorgan_or("¬(A ∨ B)", "(¬A ∨ ¬B)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_distributivity_valid() {
    let v = CnfValidator::validate_distributivity("(A ∨ (B ∧ C))", "((A ∨ B) ∧ (A ∨ C))");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_distributivity_valid_symmetric_input() {
    let v = CnfValidator::validate_distributivity("((B ∧ C) ∨ A)", "((A ∨ B) ∧ (A ∨ C))");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_distributivity_invalid() {
    let v = CnfValidator::validate_distributivity("(A ∨ (B ∧ C))", "((A ∧ B) ∨ (A ∧ C))");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_distributivity_unsupported_shape_is_unchecked() {
    let v = CnfValidator::validate_distributivity("(A ∧ B)", "(A ∧ B)");
    assert!(v.is_unchecked(), "{v:?}");
}

// ========  ========
// Farkas certificate: real linear-combination arithmetic
// ========  ========

#[test]
fn test_farkas_valid_contradiction() {
    // x <= 1  and  x >= 2  are jointly infeasible: 1*(x - 1 <= 0) + 1*(-x + 2 <= 0) -> 1 <= 0.
    let inequalities = vec!["x <= 1".to_string(), "x >= 2".to_string()];
    let coefficients = vec![1.0, 1.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_farkas_negative_multiplier_is_invalid() {
    let inequalities = vec!["x <= 1".to_string(), "x >= 2".to_string()];
    let coefficients = vec![-1.0, 1.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_farkas_residual_variable_is_invalid() {
    // Coefficients don't cancel the variable -- not a valid certificate.
    let inequalities = vec!["x <= 1".to_string(), "y >= 2".to_string()];
    let coefficients = vec![1.0, 1.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_farkas_non_contradiction_is_invalid() {
    // x <= 5 and x >= 2 are satisfiable; combining them proves nothing.
    let inequalities = vec!["x <= 5".to_string(), "x >= 2".to_string()];
    let coefficients = vec![1.0, 1.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_farkas_unparseable_is_unchecked() {
    let inequalities = vec!["x * y <= 1".to_string()];
    let coefficients = vec![1.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_unchecked(), "{v:?}");
}

#[test]
fn test_farkas_mismatched_lengths_is_invalid() {
    let inequalities = vec!["x <= 1".to_string()];
    let coefficients = vec![1.0, 2.0];
    let v = TheoryLemmaValidator::validate_farkas(&inequalities, &coefficients, "false");
    assert!(v.is_invalid(), "{v:?}");
}

// ========  ========
// Congruence: real union-find over the given equalities
// ========  ========

#[test]
fn test_congruence_valid_direct() {
    let equalities = vec!["a = b".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a) = f(b)");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_congruence_valid_transitive() {
    let equalities = vec!["a = b".to_string(), "b = c".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a) = f(c)");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_congruence_unrelated_args_is_invalid() {
    let equalities = vec!["a = b".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a) = f(c)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_congruence_different_function_symbols_is_invalid() {
    let equalities = vec!["a = b".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a) = g(b)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_congruence_arity_mismatch_is_invalid() {
    let equalities = vec!["a = b".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a) = f(b, c)");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_congruence_multi_arg() {
    let equalities = vec!["a = c".to_string(), "b = d".to_string()];
    let v = TheoryLemmaValidator::validate_congruence(&equalities, "f(a, b) = f(c, d)");
    assert!(v.is_valid(), "{v:?}");
}

// ========  ========
// Transitivity: real bridging-term check
// ========  ========

#[test]
fn test_transitivity_valid() {
    let v = TheoryLemmaValidator::validate_transitivity("a = b", "b = c", "a = c");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_transitivity_valid_reversed_orientation() {
    let v = TheoryLemmaValidator::validate_transitivity("b = a", "c = b", "a = c");
    assert!(v.is_valid(), "{v:?}");
}

#[test]
fn test_transitivity_unrelated_equalities_is_invalid() {
    let v = TheoryLemmaValidator::validate_transitivity("a = b", "c = d", "a = d");
    assert!(v.is_invalid(), "{v:?}");
}

#[test]
fn test_transitivity_wrong_conclusion_is_invalid() {
    let v = TheoryLemmaValidator::validate_transitivity("a = b", "b = c", "a = d");
    assert!(v.is_invalid(), "{v:?}");
}

/// `Formula` is parsed from untrusted text where each leading `¬` costs one
/// nesting level, and the CNF validators clone whole subformulas while
/// building the formula they expect. `Clone` used to be a compiler-generated
/// recursive walk.
///
/// Running on a deliberately small (128 KiB) stack: returning at all is the
/// proof. The `Drop`s at the end of the closure are part of the test.
///
/// The stack size and `DEPTH` are scaled together on purpose: what is
/// pinned is the ratio, ~21 bytes per frame, which no real call frame fits
/// into. Never raise one without raising the other.
#[test]
fn test_deep_formula_clone_does_not_overflow() {
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let text = format!("{}a", "¬".repeat(DEPTH));
            let formula = parse_formula(&text).expect("negation chain should parse");

            let copy = formula.clone();
            assert!(formula_equiv(&copy, &formula));

            // Cloning through a `Vec<Formula>` (as the validators do) must
            // be iterative too.
            let wrapped = Formula::And(vec![formula]);
            let wrapped_copy = wrapped.clone();
            assert!(formula_equiv(&wrapped_copy, &wrapped));

            // The clone must render identically to the original.
            assert_eq!(copy.to_string(), text);
        })
        .expect("thread spawn should succeed");

    handle.join().expect("worker thread should not panic");
}

/// The hand-written `Clone` must reproduce every variant exactly.
#[test]
fn test_formula_clone_covers_every_variant() {
    let samples = [
        "a",
        "¬a",
        "¬¬a",
        "(a ∧ b)",
        "(a ∨ b)",
        "¬(a ∧ b)",
        "((a ∨ b) ∧ (¬c ∨ d))",
    ];

    for text in samples {
        let formula = parse_formula(text).unwrap_or_else(|| panic!("{text:?} should parse"));
        let copy = formula.clone();
        assert!(formula_equiv(&copy, &formula), "{text:?}");
        assert_eq!(copy.to_string(), formula.to_string(), "{text:?}");
    }

    // Empty operand lists survive the round trip.
    let empty_and = Formula::And(Vec::new());
    assert!(formula_equiv(&empty_and.clone(), &empty_and));
    let empty_or = Formula::Or(Vec::new());
    assert!(formula_equiv(&empty_or.clone(), &empty_or));
}
