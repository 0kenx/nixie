//! `tests`: tests for `tptp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parse_simple_fof() {
    let input = r#"
            fof(ax1, axiom, ![X]: (human(X) => mortal(X))).
            fof(ax2, axiom, human(socrates)).
            fof(conj, conjecture, mortal(socrates)).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 3);
    assert_eq!(problem.statements[0].role, TptpRole::Axiom);
    assert_eq!(problem.statements[1].role, TptpRole::Axiom);
    assert_eq!(problem.statements[2].role, TptpRole::Conjecture);
}

#[test]
fn test_parse_complex_formula() {
    let input = r#"
            fof(test, axiom, ![X,Y]: ((p(X) & q(Y)) => r(X,Y))).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 1);
}

#[test]
fn test_parse_equality() {
    let input = r#"
            fof(eq_test, axiom, ![X]: (X = X)).
            fof(neq_test, axiom, a != b).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 2);
}

#[test]
fn test_to_smtlib2() {
    let input = r#"
            fof(ax1, axiom, ![X]: (human(X) => mortal(X))).
            fof(ax2, axiom, human(socrates)).
            fof(conj, conjecture, mortal(socrates)).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    let smtlib = problem.to_smtlib2();

    assert!(smtlib.contains("(set-logic UF)"));
    assert!(smtlib.contains("(declare-sort U 0)"));
    assert!(smtlib.contains("(declare-fun human (U) Bool)"));
    assert!(smtlib.contains("(declare-fun mortal (U) Bool)"));
    assert!(smtlib.contains("(declare-const socrates U)"));
    assert!(smtlib.contains("(check-sat)"));
    // Conjecture should be negated
    assert!(smtlib.contains("(assert (not"));
}

#[test]
fn test_szs_status_theorem() {
    let result = format_tptp_result("unsat", true);
    assert_eq!(result, "% SZS status Theorem");
}

#[test]
fn test_szs_status_counter_satisfiable() {
    let result = format_tptp_result("sat", true);
    assert_eq!(result, "% SZS status CounterSatisfiable");
}

#[test]
fn test_szs_status_satisfiable() {
    let result = format_tptp_result("sat", false);
    assert_eq!(result, "% SZS status Satisfiable");
}

#[test]
fn test_szs_status_unsatisfiable() {
    let result = format_tptp_result("unsat", false);
    assert_eq!(result, "% SZS status Unsatisfiable");
}

#[test]
fn test_parse_comments() {
    let input = r#"
            % This is a comment
            fof(ax1, axiom, p).
            /* Block comment */
            fof(ax2, axiom, q).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 2);
    assert!(!problem.comments.is_empty());
}

#[test]
fn test_parse_existential() {
    let input = r#"
            fof(ex_test, axiom, ?[X]: p(X)).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 1);

    let smtlib = problem.to_smtlib2();
    assert!(smtlib.contains("exists"));
}

#[test]
fn test_parse_iff() {
    let input = r#"
            fof(iff_test, axiom, p <=> q).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 1);
}

#[test]
fn test_parse_function_terms() {
    let input = r#"
            fof(func_test, axiom, p(f(a, g(b)))).
        "#;

    let problem = TptpProblem::parse(input).expect("test operation should succeed");
    assert_eq!(problem.statements.len(), 1);

    let smtlib = problem.to_smtlib2();
    assert!(smtlib.contains("(declare-fun f (U U) U)"));
    assert!(smtlib.contains("(declare-fun g (U) U)"));
}

#[test]
fn test_axiom_free_variable_is_universally_closed() {
    // `X` is free in `p(X)` (no explicit `![X]:`), so per TPTP semantics
    // this axiom means `forall X. p(X)`. It must not be weakened to a
    // single arbitrary witness constant.
    let input = "fof(ax1, axiom, p(X)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();

    assert!(
        smtlib.contains("(forall ((X U)) (p X))"),
        "axiom free variable must be closed with forall: {smtlib}"
    );
    // The free variable must NOT be declared as a global witness
    // constant -- that would defeat the point of closing it.
    assert!(!smtlib.contains("(declare-const X U)"));
}

#[test]
fn test_hypothesis_free_variable_is_universally_closed() {
    let input = "fof(h1, hypothesis, q(Y)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();
    assert!(smtlib.contains("(forall ((Y U)) (q Y))"));
}

#[test]
fn test_conjecture_free_variable_is_still_skolemized() {
    // For the (negated) conjecture, Skolemizing the free variable as an
    // arbitrary fresh constant is sound (see module docs), so this case
    // must keep working as before -- no forall here.
    let input = "fof(conj, conjecture, p(X)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();

    assert!(smtlib.contains("(declare-const X U)"));
    assert!(smtlib.contains("(assert (not (p X)))"));
    assert!(!smtlib.contains("forall"));
}

#[test]
fn test_negated_conjecture_free_variable_is_still_skolemized() {
    let input = "fof(nc, negated_conjecture, p(X)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();

    assert!(smtlib.contains("(declare-const X U)"));
    assert!(smtlib.contains("(assert (p X))"));
    assert!(!smtlib.contains("forall"));
}

#[test]
fn test_free_variable_of_same_name_is_not_shared_across_axioms() {
    // Two independent axioms each use `X` as their own free variable.
    // Each occurrence must be closed locally; they must not collapse
    // onto one shared global witness (the old bug: both would resolve
    // to the same `(declare-const X U)`, incorrectly identifying two
    // logically unrelated variables).
    let input = "fof(ax1, axiom, p(X)).\nfof(ax2, axiom, q(X)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();

    assert!(smtlib.contains("(forall ((X U)) (p X))"));
    assert!(smtlib.contains("(forall ((X U)) (q X))"));
    assert!(!smtlib.contains("(declare-const X U)"));
}

#[test]
fn test_already_quantified_axiom_is_unaffected() {
    // `X` is already explicitly bound by `![X]:`, so `free_variables()`
    // is empty and no extra forall wrapping should be added.
    let input = "fof(ax1, axiom, ![X]: p(X)).\n";
    let problem = TptpProblem::parse(input).expect("should parse");
    let smtlib = problem.to_smtlib2();

    assert!(smtlib.contains("(assert (forall ((X U)) (p X)))"));
    // Must not be double-wrapped in a second forall.
    assert!(!smtlib.contains("(forall ((X U)) (forall"));
}

/// Stack size for the deep-nesting regression tests below. A stack overflow
/// aborts the process rather than failing a test, so *returning at all* is
/// the assertion; the small stack makes a surviving recursion detectable.
const SMALL_STACK: usize = 1 << 20;

/// Run `body` on a thread with a deliberately small stack.
fn on_small_stack<F>(name: &str, body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("test thread should spawn")
        .join()
        .expect("test thread should not panic");
}

#[test]
fn deep_negation_run_is_rejected_not_fatal() {
    on_small_stack("tptp_deep_not", || {
        // One recursive-descent frame per `~` in the old parser.
        let src = format!("fof(a, axiom, {}p).", "~".repeat(100_000));
        let mut parser = TptpParser::new(&src);
        let result = parser.parse_problem();
        // An honest error through the parser's existing channel, never an abort.
        assert!(result.is_err(), "expected a depth error, got {result:?}");
    });
}

#[test]
fn deep_paren_nesting_is_rejected_not_fatal() {
    on_small_stack("tptp_deep_parens", || {
        // ~7 recursive-descent frames per parenthesis level in the old parser.
        let src = format!(
            "fof(a, axiom, {}p{}).",
            "(".repeat(50_000),
            ")".repeat(50_000)
        );
        let mut parser = TptpParser::new(&src);
        assert!(parser.parse_problem().is_err());
    });
}

#[test]
fn deep_term_nesting_is_rejected_not_fatal() {
    on_small_stack("tptp_deep_terms", || {
        let depth = 50_000;
        let src = format!(
            "fof(a, axiom, p({}c{})).",
            "f(".repeat(depth),
            ")".repeat(depth)
        );
        let mut parser = TptpParser::new(&src);
        assert!(parser.parse_problem().is_err());
    });
}

#[test]
fn nesting_just_under_the_cap_still_parses_and_converts() {
    on_small_stack("tptp_under_cap", || {
        // 1000 `~`s is under MAX_TPTP_DEPTH, so it must parse *and* survive
        // every post-parse walk (to_smtlib2, free_variables, ...).
        let depth = 1000;
        let src = format!("fof(a, axiom, {}p).", "~".repeat(depth));
        let mut parser = TptpParser::new(&src);
        let problem = parser.parse_problem().expect("should parse under the cap");
        let smtlib = problem.to_smtlib2();
        assert!(smtlib.contains(&"(not ".repeat(depth)));
    });
}

#[test]
fn deep_term_walks_survive_under_the_cap() {
    on_small_stack("tptp_deep_walks", || {
        let depth = 1000;
        let src = format!(
            "fof(a, axiom, p(X, {}c{})).",
            "f(".repeat(depth),
            ")".repeat(depth)
        );
        let mut parser = TptpParser::new(&src);
        let problem = parser.parse_problem().expect("should parse under the cap");
        let smtlib = problem.to_smtlib2();
        // Free variable X is universally closed, and the nested term survives
        // collect_variables / collect_functions / to_smtlib2.
        assert!(smtlib.contains("(forall ((X U))"));
        assert!(smtlib.contains(&"(f ".repeat(depth)));
    });
}

#[test]
fn smtlib2_conversion_output_is_unchanged() {
    // Semantic pins over the iterative serializers.
    let mut parser = TptpParser::new(
        "fof(a, axiom, ![X]: (p(X) & (q(X) | ~r(f(X)))) ).\n\
             fof(b, axiom, (p(c) <=> q(c)) => (a != b)).",
    );
    let problem = parser.parse_problem().expect("should parse");
    let smtlib = problem.to_smtlib2();
    assert!(smtlib.contains("(assert (forall ((X U)) (and (p X) (or (q X) (not (r (f X)))))))"));
    assert!(smtlib.contains("(assert (=> (= (p c) (q c)) (not (= a b))))"));
}
