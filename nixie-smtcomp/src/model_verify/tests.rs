//! `tests`: tests for `model_verify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;

fn make_test_benchmark(content: &str) -> Benchmark {
    Benchmark {
        meta: BenchmarkMeta {
            path: PathBuf::from("/tmp/test.smt2"),
            logic: Some("QF_LIA".to_string()),
            expected_status: Some(ExpectedStatus::Sat),
            file_size: content.len() as u64,
            category: None,
            structural_features: None,
        },
        content: content.to_string(),
    }
}

#[test]
fn test_model_creation() {
    let mut model = Model::new();
    model.add_bool("x", true);
    model.add_int("y", 42);
    model.add_real("z", "3.14");

    assert_eq!(model.len(), 3);
    assert!(!model.is_empty());
    assert_eq!(model.bools.get("x"), Some(&true));
    assert_eq!(model.ints.get("y"), Some(&42));
}

#[test]
fn test_model_smtlib_output() {
    let mut model = Model::new();
    model.add_bool("b", true);
    model.add_int("i", -5);

    let output = model.to_smtlib();
    assert!(output.contains("(model"));
    assert!(output.contains("define-fun b"));
    assert!(output.contains("define-fun i"));
}

#[test]
fn test_verification_result_not_applicable() {
    let result = VerificationResult::not_applicable("test.smt2", BenchmarkStatus::Unsat);
    assert!(!result.verified);
    assert!(result.model.is_none());
}

#[test]
fn test_verification_summary() {
    let results = vec![
        VerificationResult::success("a.smt2", Model::new(), Duration::from_millis(10)),
        VerificationResult::success("b.smt2", Model::new(), Duration::from_millis(20)),
        VerificationResult::not_applicable("c.smt2", BenchmarkStatus::Unsat),
    ];

    let summary = VerificationSummary::from_results(&results);
    assert_eq!(summary.total_sat, 2);
    assert_eq!(summary.verified_valid, 2);
    assert_eq!(summary.not_applicable, 1);
    assert!(summary.all_valid());
}

#[test]
fn test_model_verifier() {
    let benchmark = make_test_benchmark(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)",
    );

    let result = SingleResult::new(
        &benchmark.meta,
        BenchmarkStatus::Sat,
        Duration::from_millis(100),
    );

    let verifier = ModelVerifier::new();
    let verification = verifier.verify(&benchmark, &result);

    // Should attempt verification since result was SAT
    assert!(verification.verified || verification.error.is_some());
}

/// `extract_model` used to always report `x -> 0` (a hardcoded
/// placeholder) regardless of the actual constraint. `(assert (= x 5))`
/// has exactly one satisfying value for `x`; the extracted model must
/// report that real value, not the old placeholder.
#[test]
fn test_extracted_model_reports_real_solver_values_not_placeholders() {
    let benchmark = make_test_benchmark(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 5))\n(check-sat)",
    );
    let result = SingleResult::new(
        &benchmark.meta,
        BenchmarkStatus::Sat,
        Duration::from_millis(100),
    );

    let verification = ModelVerifier::new().verify(&benchmark, &result);

    assert!(
        verification.verified,
        "expected verification to run: {verification:?}"
    );
    assert_eq!(
        verification.model_valid,
        Some(true),
        "x = 5 genuinely satisfies (= x 5): {verification:?}"
    );
    let model = verification
        .model
        .as_ref()
        .expect("a model must be reported for a verified sat result");
    assert_eq!(
        model.ints.get("x"),
        Some(&5),
        "extracted model must report the real solved value (5), not a fabricated \
             placeholder: {model:?}"
    );
}

/// Every top-level assertion must be checked, not just the first one.
/// Two assertions pin `x` and `y` to distinct, non-default values;
/// the old placeholder extractor (`Bool -> true`, `Int -> 0`,
/// `Real -> 0.0`) would have reported wrong values for both.
#[test]
fn test_extracted_model_checks_every_assertion() {
    let benchmark = make_test_benchmark(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n\
             (assert (= x 7))\n(assert (= y (+ x 3)))\n(check-sat)",
    );
    let result = SingleResult::new(
        &benchmark.meta,
        BenchmarkStatus::Sat,
        Duration::from_millis(100),
    );

    let verification = ModelVerifier::new().verify(&benchmark, &result);

    assert_eq!(verification.model_valid, Some(true), "{verification:?}");
    let model = verification.model.as_ref().expect("model must be present");
    assert_eq!(model.ints.get("x"), Some(&7), "{model:?}");
    assert_eq!(model.ints.get("y"), Some(&10), "{model:?}");
}

/// `:named` assertions used to be silently skipped by the re-solve loop
/// (only plain `Assert` was handled), so a benchmark relying on one
/// would be verified against a strictly weaker formula than it actually
/// states. `(! (= x 9) :named x-is-nine)` must be asserted and checked
/// like any other top-level assertion.
#[test]
fn test_named_assertions_are_asserted_and_checked() {
    let benchmark = make_test_benchmark(
        "(set-logic QF_LIA)\n(declare-const x Int)\n\
             (assert (! (= x 9) :named x-is-nine))\n(check-sat)",
    );
    let result = SingleResult::new(
        &benchmark.meta,
        BenchmarkStatus::Sat,
        Duration::from_millis(100),
    );

    let verification = ModelVerifier::new().verify(&benchmark, &result);

    assert_eq!(verification.model_valid, Some(true), "{verification:?}");
    let model = verification.model.as_ref().expect("model must be present");
    assert_eq!(
        model.ints.get("x"),
        Some(&9),
        "the :named assertion must actually constrain x: {model:?}"
    );
}

/// A Boolean constant forced to `false` must be reported as `false`,
/// not the old placeholder that always reported `true` regardless of
/// the actual constraint.
#[test]
fn test_extracted_bool_value_is_not_always_true() {
    let benchmark = make_test_benchmark("(declare-const b Bool)\n(assert (not b))\n(check-sat)");
    let result = SingleResult::new(
        &benchmark.meta,
        BenchmarkStatus::Sat,
        Duration::from_millis(100),
    );

    let verification = ModelVerifier::new().verify(&benchmark, &result);

    assert_eq!(verification.model_valid, Some(true), "{verification:?}");
    let model = verification.model.as_ref().expect("model must be present");
    assert_eq!(
        model.bools.get("b"),
        Some(&false),
        "(assert (not b)) forces b = false: {model:?}"
    );
}
