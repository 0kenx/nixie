//! `tests`: tests for `conversion`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use proptest::prelude::*;

#[test]
fn test_converter_new() {
    let converter = FormatConverter::new();
    assert!(!converter.strict_mode);
    assert!(converter.add_comments);
}

#[test]
fn test_converter_with_settings() {
    let converter = FormatConverter::new().strict_mode(true).add_comments(false);
    assert!(converter.strict_mode);
    assert!(!converter.add_comments);
}

#[test]
fn test_conversion_error_display() {
    let err = ConversionError::UnsupportedConversion {
        from: "DRAT".to_string(),
        to: "Coq".to_string(),
    };
    assert!(err.to_string().contains("Unsupported conversion"));
}

// DRAT to Alethe conversion tests

#[test]
fn test_drat_to_alethe_empty() {
    let converter = FormatConverter::new();
    let drat = DratProof::new();
    let alethe = converter
        .drat_to_alethe(&drat, &[])
        .expect("test operation should succeed");

    assert!(alethe.is_empty());
}

#[test]
fn test_drat_to_alethe_single_clause() {
    let converter = FormatConverter::new();
    let mut drat = DratProof::new();
    drat.add_clause(vec![1, 2, -3]);

    let alethe = converter
        .drat_to_alethe(&drat, &[vec![1, 2, -3]])
        .expect("test operation should succeed");

    assert_eq!(alethe.len(), 1);
    let output = alethe.to_string();
    assert!(output.contains("p1"));
    assert!(output.contains("p2"));
    assert!(output.contains("(not p3)"));
}

#[test]
fn test_drat_to_alethe_multiple_clauses() {
    let converter = FormatConverter::new();
    let mut drat = DratProof::new();
    drat.add_clause(vec![1, 2]);
    drat.add_clause(vec![-1, 3]);
    drat.add_clause(vec![-2, 4]);
    drat.add_clause(vec![2, -3]);

    let input_clauses = vec![vec![1, 2], vec![-1, 3], vec![-2, 4], vec![2, -3]];
    let alethe = converter
        .drat_to_alethe(&drat, &input_clauses)
        .expect("test operation should succeed");

    assert_eq!(alethe.len(), 4);
    // Every clause matches an input clause, so all steps are Input.
    let output = alethe.to_string();
    assert!(output.contains(":rule input"));
    assert!(!output.contains(":rule resolution"));
}

#[test]
fn test_drat_to_alethe_derived_clause_is_rejected() {
    // A DRAT proof frequently contains clauses that are *derived*
    // (learned via resolution/RUP) rather than copied from the input
    // problem. Plain DRAT carries no witness data for how such a clause
    // was derived, so the converter must refuse to fabricate a
    // resolution chain for it instead of silently guessing one.
    let converter = FormatConverter::new();
    let mut drat = DratProof::new();
    drat.add_clause(vec![1, 2]);
    // This clause does not match the (only) supplied input clause.
    drat.add_clause(vec![3, 4]);

    let result = converter.drat_to_alethe(&drat, &[vec![1, 2]]);
    assert!(result.is_err());
    match result {
        Err(ConversionError::InformationLoss { reason }) => {
            assert!(reason.contains("derived clause"));
        }
        other => panic!("Expected InformationLoss error, got {other:?}"),
    }
}

#[test]
fn test_drat_to_alethe_with_deletion_non_strict() {
    let converter = FormatConverter::new();
    let mut drat = DratProof::new();
    drat.add_clause(vec![1, 2]);
    drat.delete_clause(vec![1, 2]);
    drat.add_clause(vec![3, 4]);

    let input_clauses = vec![vec![1, 2], vec![3, 4]];
    // Should succeed in non-strict mode, skipping deletion
    let alethe = converter
        .drat_to_alethe(&drat, &input_clauses)
        .expect("test operation should succeed");

    // Only the additions should be present
    assert_eq!(alethe.len(), 2);
}

#[test]
fn test_drat_to_alethe_with_deletion_strict() {
    let converter = FormatConverter::new().strict_mode(true);
    let mut drat = DratProof::new();
    drat.add_clause(vec![1, 2]);
    drat.delete_clause(vec![1, 2]);

    // Should fail in strict mode
    let result = converter.drat_to_alethe(&drat, &[vec![1, 2]]);
    assert!(result.is_err());

    if let Err(ConversionError::InformationLoss { reason }) = result {
        assert!(reason.contains("monotonic"));
    } else {
        panic!("Expected InformationLoss error");
    }
}

#[test]
fn test_drat_to_alethe_empty_clause() {
    let converter = FormatConverter::new();
    let mut drat = DratProof::new();
    drat.add_clause(vec![1]);
    drat.add_clause(vec![-1]);
    drat.add_clause(vec![]); // Empty clause (contradiction)

    let input_clauses = vec![vec![1], vec![-1], vec![]];
    let alethe = converter
        .drat_to_alethe(&drat, &input_clauses)
        .expect("test operation should succeed");

    assert_eq!(alethe.len(), 3);
    let output = alethe.to_string();
    // Empty clause represented as (cl)
    assert!(output.contains("(cl)"));
}

// Alethe to LFSC conversion tests

#[test]
fn test_alethe_to_lfsc_empty() {
    let converter = FormatConverter::new();
    let alethe = AletheProof::new();
    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    // Should have the boolean signature
    assert!(!lfsc.is_empty());
    let output = lfsc.to_string();
    assert!(output.contains("formula"));
    assert!(output.contains("proof"));
}

#[test]
fn test_alethe_to_lfsc_assumption() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();
    alethe.assume("(= x 5)");

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("t1"));
    assert!(output.contains("proof"));
}

#[test]
fn test_alethe_to_lfsc_resolution() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();
    let a1 = alethe.assume("(or p q)");
    let a2 = alethe.assume("(not p)");
    alethe.resolution(vec!["q".to_string()], vec![a1, a2]);

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("resolution"));
    assert!(output.contains("t1"));
    assert!(output.contains("t2"));
    assert!(output.contains("t3"));
}

#[test]
fn test_alethe_to_lfsc_equality_rules() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();

    alethe.step_simple(vec!["(= x x)".to_string()], AletheRule::EqRefl);
    alethe.step_simple(vec!["(= y x)".to_string()], AletheRule::EqSymm);

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("eq_refl"));
    assert!(output.contains("eq_symm"));
}

#[test]
fn test_alethe_to_lfsc_anchor() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();

    alethe.anchor(vec![("x".to_string(), "Int".to_string())]);

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("anchor1"));
}

#[test]
fn test_alethe_to_lfsc_define_fun() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();

    alethe.define_fun(
        "f",
        vec![("x".to_string(), "Int".to_string())],
        "Int",
        "(+ x 1)",
    );

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("(define f"));
}

#[test]
fn test_alethe_to_lfsc_with_comments() {
    let converter = FormatConverter::new().add_comments(true);
    let mut alethe = AletheProof::new();
    alethe.assume("(= x 5)");

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(output.contains("t1_formula"));
}

#[test]
fn test_alethe_to_lfsc_without_comments() {
    let converter = FormatConverter::new().add_comments(false);
    let mut alethe = AletheProof::new();
    alethe.assume("(= x 5)");

    let lfsc = converter
        .alethe_to_lfsc(&alethe)
        .expect("test operation should succeed");

    let output = lfsc.to_string();
    assert!(!output.contains("t1_formula"));
}

#[test]
fn test_alethe_to_lfsc_unsupported_rule() {
    let converter = FormatConverter::new();
    let mut alethe = AletheProof::new();

    // Use a rule that doesn't have LFSC mapping
    alethe.step_simple(vec!["p".to_string()], AletheRule::Skolem);

    let result = converter.alethe_to_lfsc(&alethe);
    assert!(result.is_err());

    if let Err(ConversionError::UnsupportedConversion { from, to }) = result {
        assert!(from.contains("Skolem"));
        assert_eq!(to, "LFSC");
    } else {
        panic!("Expected UnsupportedConversion error");
    }
}

// Helper function tests

#[test]
fn test_term_to_lfsc_term_literals() {
    assert!(matches!(
        FormatConverter::term_to_lfsc_term("true"),
        Ok(LfscTerm::True)
    ));
    assert!(matches!(
        FormatConverter::term_to_lfsc_term("false"),
        Ok(LfscTerm::False)
    ));
    assert!(matches!(
        FormatConverter::term_to_lfsc_term("42"),
        Ok(LfscTerm::IntLit(42))
    ));
}

#[test]
fn test_term_to_lfsc_term_variable() {
    if let Ok(LfscTerm::Var(name)) = &FormatConverter::term_to_lfsc_term("x") {
        assert_eq!(name, "x");
    } else {
        panic!("Expected Var term");
    }
}

#[test]
fn test_term_to_lfsc_term_application() {
    if let Ok(LfscTerm::App(func, args)) = &FormatConverter::term_to_lfsc_term("(+ x y)") {
        assert_eq!(func, "+");
        assert_eq!(args.len(), 2);
    } else {
        panic!("Expected App term");
    }
}

#[test]
fn test_term_to_lfsc_term_nested() {
    // Test nested s-expressions
    if let Ok(LfscTerm::App(func, args)) = &FormatConverter::term_to_lfsc_term("(+ (* 2 x) y)") {
        assert_eq!(func, "+");
        assert_eq!(args.len(), 2);

        // First arg should be (* 2 x)
        if let LfscTerm::App(inner_func, inner_args) = &args[0] {
            assert_eq!(inner_func, "*");
            assert_eq!(inner_args.len(), 2);
        } else {
            panic!("Expected nested App term");
        }
    } else {
        panic!("Expected App term");
    }
}

/// The two empty-s-expression rejections the iterative parser inherited
/// from the old `parse_sexpr` must still fire, with the same message.
#[test]
fn test_term_to_lfsc_term_empty_sexpr_is_rejected() {
    for input in ["()", "(   )", "(+ ())"] {
        match FormatConverter::term_to_lfsc_term(input) {
            Err(ConversionError::InvalidSource { reason }) => {
                assert_eq!(reason, "Empty s-expression", "input {input:?}");
            }
            other => panic!("expected InvalidSource for {input:?}, got {other:?}"),
        }
    }
}

/// Deeply nested s-expressions must not overflow the native stack.
///
/// This is the regression test for the old mutual recursion between
/// `term_to_lfsc_term` and `parse_sexpr`, which burned one native frame per
/// nesting level. Running on a deliberately small (128 KiB) stack: returning
/// at all is the proof.
///
/// The parser is quadratic in the nesting depth (each level re-tokenizes
/// the remainder), so the depth is chosen to stay fast while still being
/// far beyond what 128 KiB of call frames could hold. The stack size and
/// `DEPTH` are scaled together on purpose: what is pinned is the ratio,
/// ~52 bytes per frame -- still under a single frame of the old mutual
/// recursion. Never raise one without raising the other.
#[test]
fn test_term_to_lfsc_term_deeply_nested_does_not_overflow() {
    const DEPTH: usize = 2_500;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut input = String::with_capacity(DEPTH * 4 + 8);
            for _ in 0..DEPTH {
                input.push_str("(f ");
            }
            input.push('x');
            for _ in 0..DEPTH {
                input.push(')');
            }

            let term = FormatConverter::term_to_lfsc_term(&input)
                .expect("deeply nested s-expression should parse");

            // Walk the spine iteratively to confirm the shape.
            let mut depth = 0usize;
            let mut node = &term;
            while let LfscTerm::App(func, args) = node {
                assert_eq!(func, "f");
                assert_eq!(args.len(), 1);
                let Some(first) = args.first() else { break };
                node = first;
                depth += 1;
            }
            assert!(matches!(node, LfscTerm::Var(v) if v == "x"));

            // `LfscTerm` (in the `lfsc` module) now has an iterative
            // `Drop`, so `term` going out of scope here exercises it
            // instead of overflowing the native stack.

            depth
        })
        .expect("thread spawn should succeed");

    assert_eq!(
        handle.join().expect("worker thread should not panic"),
        DEPTH
    );
}

#[test]
fn test_term_to_lfsc_term_negative_number() {
    if let Ok(LfscTerm::IntLit(n)) = FormatConverter::term_to_lfsc_term("-42") {
        assert_eq!(n, -42);
    } else {
        panic!("Expected IntLit term");
    }
}

#[test]
fn test_term_to_lfsc_term_rational() {
    if let Ok(LfscTerm::RatLit(num, den)) = FormatConverter::term_to_lfsc_term("3/4") {
        assert_eq!(num, 3);
        assert_eq!(den, 4);
    } else {
        panic!("Expected RatLit term");
    }
}

#[test]
fn test_term_to_lfsc_term_negative_rational() {
    if let Ok(LfscTerm::RatLit(num, den)) = FormatConverter::term_to_lfsc_term("-5/7") {
        assert_eq!(num, -5);
        assert_eq!(den, 7);
    } else {
        panic!("Expected RatLit term");
    }
}

#[test]
fn test_term_to_lfsc_term_complex_nested() {
    // (= (+ x (* 3 y)) z)
    let term = "(= (+ x (* 3 y)) z)";
    let result = FormatConverter::term_to_lfsc_term(term);

    assert!(result.is_ok());
    if let Ok(LfscTerm::App(func, args)) = &result {
        assert_eq!(func, "=");
        assert_eq!(args.len(), 2);
    } else {
        panic!("Expected App term");
    }
}

#[test]
fn test_tokenize_sexpr_simple() {
    let tokens = FormatConverter::tokenize_sexpr("+ x y").expect("test operation should succeed");
    assert_eq!(tokens, vec!["+", "x", "y"]);
}

#[test]
fn test_tokenize_sexpr_nested() {
    let tokens =
        FormatConverter::tokenize_sexpr("+ (- x y) z").expect("test operation should succeed");
    assert_eq!(tokens, vec!["+", "(- x y)", "z"]);
}

#[test]
fn test_tokenize_sexpr_deeply_nested() {
    let tokens =
        FormatConverter::tokenize_sexpr("f (g (h x)) y").expect("test operation should succeed");
    assert_eq!(tokens, vec!["f", "(g (h x))", "y"]);
}

#[test]
fn test_tokenize_sexpr_unbalanced() {
    let result = FormatConverter::tokenize_sexpr("+ (x y z");
    assert!(result.is_err());

    if let Err(ConversionError::InvalidSource { reason }) = result {
        assert!(reason.contains("Unbalanced parentheses"));
    } else {
        panic!("Expected InvalidSource error");
    }
}

#[test]
fn test_parse_sort_basic() {
    assert!(matches!(
        FormatConverter::parse_sort("Bool"),
        Ok(LfscSort::Bool)
    ));
    assert!(matches!(
        FormatConverter::parse_sort("Int"),
        Ok(LfscSort::Int)
    ));
    assert!(matches!(
        FormatConverter::parse_sort("Real"),
        Ok(LfscSort::Real)
    ));
}

#[test]
fn test_parse_sort_bitvector() {
    if let Ok(LfscSort::BitVec(width)) = FormatConverter::parse_sort("(_ BitVec 32)") {
        assert_eq!(width, 32);
    } else {
        panic!("Expected BitVec sort");
    }
}

#[test]
fn test_parse_sort_named() {
    if let Ok(LfscSort::Named(name)) = FormatConverter::parse_sort("MySort") {
        assert_eq!(name, "MySort");
    } else {
        panic!("Expected Named sort");
    }
}

#[test]
fn test_information_loss_error_display() {
    let err = ConversionError::InformationLoss {
        reason: "test reason".to_string(),
    };
    assert!(err.to_string().contains("Information loss"));
    assert!(err.to_string().contains("test reason"));
}

#[test]
fn test_invalid_source_error_display() {
    let err = ConversionError::InvalidSource {
        reason: "bad input".to_string(),
    };
    assert!(err.to_string().contains("Invalid source"));
    assert!(err.to_string().contains("bad input"));
}

#[test]
fn test_conversion_failed_error_display() {
    let err = ConversionError::ConversionFailed {
        reason: "conversion issue".to_string(),
    };
    assert!(err.to_string().contains("Conversion failed"));
    assert!(err.to_string().contains("conversion issue"));
}

// Property-based tests

proptest! {
    /// DRAT to Alethe conversion should never lose steps for Add clauses
    /// that are genuinely present in the supplied input clause set
    /// (except deletions, which are dropped in non-strict mode).
    #[test]
    fn prop_drat_to_alethe_preserves_additions(
        clauses in prop::collection::vec(
            prop::collection::vec(-100i32..100i32, 0..5),
            0..20
        )
    ) {
        let converter = FormatConverter::new();
        let mut drat = DratProof::new();

        let mut add_count = 0;
        for clause in &clauses {
            drat.add_clause(clause.clone());
            add_count += 1;
        }

        // Every added clause is also a genuine input clause here, so the
        // conversion must succeed (no fabricated derivations required).
        let alethe = converter
            .drat_to_alethe(&drat, &clauses)
            .expect("test operation should succeed");

        // Alethe should have the same number of steps as DRAT additions
        prop_assert_eq!(alethe.len(), add_count);
    }

    /// DRAT to Alethe conversion should fail in strict mode with deletions
    #[test]
    fn prop_drat_deletion_strict_mode_fails(
        clauses in prop::collection::vec(-100i32..100i32, 1..5)
    ) {
        let converter = FormatConverter::new().strict_mode(true);
        let mut drat = DratProof::new();

        drat.add_clause(clauses.clone());
        drat.delete_clause(clauses.clone());

        let result = converter.drat_to_alethe(&drat, &[clauses]);
        prop_assert!(result.is_err());
    }

    /// Alethe to LFSC conversion should always produce non-empty LFSC (due to signature)
    #[test]
    fn prop_alethe_to_lfsc_nonempty(
        num_assumptions in 0usize..10
    ) {
        let converter = FormatConverter::new();
        let mut alethe = AletheProof::new();

        for i in 0..num_assumptions {
            alethe.assume(format!("p{}", i));
        }

        let lfsc = converter.alethe_to_lfsc(&alethe).expect("test operation should succeed");

        // LFSC should never be empty because of the boolean signature
        prop_assert!(!lfsc.is_empty());
    }

    /// Term parsing should be deterministic
    #[test]
    fn prop_term_parsing_deterministic(
        term in "[a-z][a-z0-9]{0,5}"
    ) {
        let result1 = FormatConverter::term_to_lfsc_term(&term);
        let result2 = FormatConverter::term_to_lfsc_term(&term);

        prop_assert_eq!(
            result1.is_ok(),
            result2.is_ok(),
            "Parsing determinism violated"
        );
    }

    /// Sort parsing should accept basic sorts
    #[test]
    fn prop_sort_parsing_basic(
        sort in prop::sample::select(vec!["Bool", "Int", "Real"])
    ) {
        let result = FormatConverter::parse_sort(sort);
        prop_assert!(result.is_ok());
    }

    /// BitVec parsing should handle various widths
    #[test]
    fn prop_bitvec_parsing(
        width in 1u32..256
    ) {
        let sort_str = format!("(_ BitVec {})", width);
        let result = FormatConverter::parse_sort(&sort_str);

        prop_assert!(result.is_ok());
        if let Ok(LfscSort::BitVec(w)) = result {
            prop_assert_eq!(w, width);
        }
    }

    /// Conversion errors should always have non-empty messages
    #[test]
    fn prop_conversion_errors_nonempty(
        reason in "[a-zA-Z ]{1,50}"
    ) {
        let errors = vec![
            ConversionError::InformationLoss { reason: reason.clone() },
            ConversionError::InvalidSource { reason: reason.clone() },
            ConversionError::ConversionFailed { reason },
        ];

        for err in errors {
            let msg = err.to_string();
            prop_assert!(!msg.is_empty());
        }
    }

    /// DRAT clauses with zero literals should be handled correctly
    #[test]
    fn prop_drat_empty_clause_handling(
        prefix_clauses in prop::collection::vec(
            prop::collection::vec(-10i32..10i32, 1..3),
            0..5
        )
    ) {
        let converter = FormatConverter::new();
        let mut drat = DratProof::new();

        // Add prefix clauses
        for clause in &prefix_clauses {
            drat.add_clause(clause.clone());
        }

        // Add empty clause (contradiction)
        drat.add_clause(vec![]);

        // All added clauses (including the empty one) are genuine input
        // clauses here, so no derivation is required.
        let mut input_clauses = prefix_clauses;
        input_clauses.push(vec![]);

        let alethe = converter
            .drat_to_alethe(&drat, &input_clauses)
            .expect("test operation should succeed");

        // Should successfully convert
        prop_assert!(!alethe.is_empty());
    }

    /// Alethe to LFSC with multiple resolution steps
    #[test]
    fn prop_alethe_resolution_chain(
        chain_length in 1usize..10
    ) {
        let converter = FormatConverter::new();
        let mut alethe = AletheProof::new();

        // Build a chain of resolution steps
        let mut indices = Vec::new();
        for i in 0..chain_length {
            let idx = alethe.assume(format!("p{}", i));
            indices.push(idx);
        }

        // Add resolution step using first two assumptions
        if indices.len() >= 2 {
            alethe.resolution(
                vec!["q".to_string()],
                vec![indices[0], indices[1]]
            );
        }

        let lfsc = converter.alethe_to_lfsc(&alethe).expect("test operation should succeed");

        // Should succeed
        prop_assert!(!lfsc.is_empty());
    }

    /// FormatConverter settings should be preserved
    #[test]
    fn prop_converter_settings_preserved(
        strict in prop::bool::ANY,
        comments in prop::bool::ANY
    ) {
        let converter = FormatConverter::new()
            .strict_mode(strict)
            .add_comments(comments);

        prop_assert_eq!(converter.strict_mode, strict);
        prop_assert_eq!(converter.add_comments, comments);
    }
}
