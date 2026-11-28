//! `tests`: tests for `model_counter`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_model_counter_creation() {
    let counter = ModelCounter::new();
    assert_eq!(counter.samples, 1000);
    assert_eq!(counter.confidence, 0.95);
}

#[test]
fn test_model_counter_with_samples() {
    let counter = ModelCounter::new().with_samples(5000);
    assert_eq!(counter.samples, 5000);
}

#[test]
fn test_exact_counting_small_formula() {
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    // x OR y has exactly 3 satisfying assignments out of 4.
    let script = r#"
            (declare-const x Bool)
            (declare-const y Bool)
            (assert (or x y))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::Exact);

    assert!(result.is_exact, "small formula should be fully enumerated");
    assert_eq!(result.status, CountStatus::Exact);
    assert_eq!(result.estimated_count, 3.0);
    assert_eq!(result.lower_bound, 3.0);
    assert_eq!(result.upper_bound, 3.0);
}

#[test]
fn test_exact_counting_unsat_is_zero() {
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const x Bool)
            (assert x)
            (assert (not x))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::Exact);

    assert!(result.is_exact);
    assert_eq!(result.estimated_count, 0.0);
}

#[test]
fn test_exact_counting_cap_reports_lower_bound_honestly() {
    let mut ctx = Context::new();
    // 4 free Boolean variables => 16 models; cap enumeration at 3.
    let counter = ModelCounter::new().with_samples(3);

    let script = r#"
            (declare-const a Bool)
            (declare-const b Bool)
            (declare-const c Bool)
            (declare-const d Bool)
            (assert (or a (not a)))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::Exact);

    assert!(
        !result.is_exact,
        "capped enumeration must not claim exactness"
    );
    assert!(result.capped);
    assert_eq!(result.status, CountStatus::LowerBoundCapped);
    assert_eq!(result.estimated_count, 3.0);
    assert!(result.upper_bound.is_infinite());
}

#[test]
fn test_approximate_counting_small_formula_is_exact_via_fallback() {
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const x Bool)
            (declare-const y Bool)
            (assert (or x y))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::ApproximateSampling);

    // The variable space is tiny, so approximate mode should honestly
    // fall back to full enumeration and report the *exact* count rather
    // than pretending it is merely an estimate.
    assert!(result.estimated_count > 0.0);
    assert!(result.lower_bound > 0.0);
    assert!(result.upper_bound >= result.estimated_count);
    assert!(result.is_exact);
    assert_eq!(result.estimated_count, 3.0);
}

#[test]
fn test_approximate_counting_unsat_is_honest() {
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const x Bool)
            (assert x)
            (assert (not x))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::ApproximateSampling);

    assert!(result.is_exact);
    assert_eq!(result.estimated_count, 0.0);
    assert_eq!(result.status, CountStatus::Exact);
}

#[test]
fn test_approximate_counting_uses_real_solver_calls() {
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const x Bool)
            (declare-const y Bool)
            (assert (or x y))
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::ApproximateSampling);
    // At minimum: the initial check-sat plus each enumeration round.
    assert!(result.samples > 0, "must actually invoke the solver");
}

#[test]
fn test_format_model_count_exact() {
    let result = ModelCountResult {
        estimated_count: 3.0,
        lower_bound: 3.0,
        upper_bound: 3.0,
        samples: 4,
        confidence: 1.0,
        is_exact: true,
        capped: false,
        status: CountStatus::Exact,
        note: "exact count via blocking-clause enumeration (3 model(s) found)".to_string(),
        time_ms: 10,
    };

    let formatted = format_model_count(&result);
    assert!(formatted.contains("Exact count: 3"));
    assert!(formatted.contains("Note:"));
}

#[test]
fn test_format_model_count_capped() {
    let result = ModelCountResult {
        estimated_count: 100.0,
        lower_bound: 100.0,
        upper_bound: f64::INFINITY,
        samples: 100,
        confidence: 1.0,
        is_exact: false,
        capped: true,
        status: CountStatus::LowerBoundCapped,
        note: "stopped after the configured cap of 100 model(s)".to_string(),
        time_ms: 50,
    };

    let formatted = format_model_count(&result);
    assert!(formatted.contains("At least 100"));
    assert!(!formatted.contains("Exact count"));
}

#[test]
fn test_never_reports_zero_for_satisfiable_formula() {
    // Regression test for the original bug: exact mode used to always
    // report 0 (with `is_exact: true`) regardless of the formula.
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const x Bool)
            (assert x)
        "#;

    let result = counter.count(&mut ctx, script, CountingMethod::Exact);
    assert_eq!(result.estimated_count, 1.0);
    assert!(result.is_exact);
}

// ========  ========
// Regression tests for the pathological-runtime fix: enumeration used
// to have no way to stop short of the configured `--count-samples` cap
// (default 1000), so a formula with an unbounded-domain variable (Int,
// Real) could force up to 1000 sequential solver calls over an
// ever-growing blocking-clause assertion set -- observed to take
// anywhere from a few seconds to several minutes depending on machine
// load, even for a "trivial" formula with only a couple of declared
// variables. `enumerable_domain_size` + the wall-clock budget in
// `enumerate_models_bounded` bound this properly.
// ========  ========

/// Wall-clock duration assertions here are flaky under shared-machine /
/// CI load (a loaded box can blow a generous budget on an otherwise-fast
/// operation with no bug involved), matching the convention already
/// established in `tests/benchmark.rs`. Gate them behind
/// `NIXIE_TIMING_TESTS=1`; the underlying solve/count still runs and is
/// checked for correctness either way.
fn timing_asserts_enabled() -> bool {
    std::env::var("NIXIE_TIMING_TESTS").as_deref() == Ok("1")
}

fn assert_within_budget(elapsed: std::time::Duration, budget_ms: u128, label: &str) {
    if timing_asserts_enabled() {
        assert!(
            elapsed.as_millis() < budget_ms,
            "{label} took too long: {elapsed:?}"
        );
    }
}

#[test]
fn test_enumerable_domain_size_all_bool() {
    let model = vec![
        ("x".to_string(), "Bool".to_string(), "true".to_string()),
        ("y".to_string(), "Bool".to_string(), "false".to_string()),
    ];
    assert_eq!(enumerable_domain_size(&model), Some(4));
}

#[test]
fn test_enumerable_domain_size_bitvec() {
    let model = vec![
        (
            "x".to_string(),
            "(_ BitVec 4)".to_string(),
            "#b0000".to_string(),
        ),
        ("y".to_string(), "Bool".to_string(), "true".to_string()),
    ];
    // 2^4 (BitVec 4) * 2 (Bool) = 32.
    assert_eq!(enumerable_domain_size(&model), Some(32));
}

#[test]
fn test_enumerable_domain_size_none_for_unbounded_int() {
    let model = vec![("x".to_string(), "Int".to_string(), "0".to_string())];
    assert_eq!(enumerable_domain_size(&model), None);
}

#[test]
fn test_enumerable_domain_size_none_for_unbounded_real() {
    let model = vec![("x".to_string(), "Real".to_string(), "0.0".to_string())];
    assert_eq!(enumerable_domain_size(&model), None);
}

#[test]
fn test_enumerable_domain_size_none_on_overflow() {
    // A single 200-bit BitVec's domain (2^200) does not fit in a u128;
    // this must honestly bail out to "unbounded" rather than silently
    // wrapping or panicking on overflow.
    let model = vec![(
        "x".to_string(),
        "(_ BitVec 200)".to_string(),
        "#b0".to_string(),
    )];
    assert_eq!(enumerable_domain_size(&model), None);
}

#[test]
fn test_exact_counting_tautology_over_finite_domain_stops_at_domain_boundary() {
    // 8 free Boolean variables under a tautological assertion: every one
    // of the 2^8 = 256 possible assignments is a genuine model. With the
    // default cap of 1000 (well above 256), unbounded enumeration would
    // still terminate correctly, but only after wastefully spending a
    // 257th `check_sat` call purely to have the solver "confirm" UNSAT --
    // the domain-size early exit skips that, and this must remain fast
    // and exact either way.
    let mut ctx = Context::new();
    let counter = ModelCounter::new();

    let script = r#"
            (declare-const a Bool)
            (declare-const b Bool)
            (declare-const c Bool)
            (declare-const d Bool)
            (declare-const e Bool)
            (declare-const f Bool)
            (declare-const g Bool)
            (declare-const h Bool)
            (assert (or a (not a)))
        "#;

    let start = std::time::Instant::now();
    let result = counter.count(&mut ctx, script, CountingMethod::Exact);
    let elapsed = start.elapsed();

    assert!(result.is_exact, "full finite domain must be exact");
    assert_eq!(result.status, CountStatus::Exact);
    assert_eq!(result.estimated_count, 256.0);
    assert_eq!(result.samples, 256);
    assert!(!result.capped);
    assert_within_budget(elapsed, 3_000, "8-boolean-variable tautology exact count");
}

#[test]
fn test_exact_counting_unbounded_domain_is_bounded_not_pathological() {
    // Regression test for the core fix: a formula with unbounded-domain
    // (`Int`) variables and no upper bound has infinitely many models, so
    // enumeration can never reach the "solver reports unsat" exit and,
    // before this fix, would always spend the full `--count-samples`
    // budget (default 1000) worth of sequential solver calls over an
    // ever-growing assertion set -- the empirically pathological case.
    //
    // Shrink the wall-clock safety net for this counter only, so the
    // test itself stays fast while still genuinely exercising the same
    // code path that bounds the production default. (The ceiling is set
    // on the counter, not through the process environment, which tests
    // running on other threads of the same process may read.)
    let mut ctx = Context::new();
    // A large sample cap: without the wall-clock backstop this would be
    // free to run up to 5000 sequential solver calls.
    let counter = ModelCounter::new()
        .with_samples(5000)
        .with_wall_clock_budget(std::time::Duration::from_millis(200));

    let script = r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (>= x 0))
            (assert (>= y 0))
        "#;

    let start = std::time::Instant::now();
    let result = counter.count(&mut ctx, script, CountingMethod::Exact);
    let elapsed = start.elapsed();

    // A generous margin (well beyond the 200ms budget) that tolerates
    // heavy scheduling contention without ever tolerating the old
    // unbounded-up-to-5000-solves behavior this test guards against.
    assert!(
        elapsed < std::time::Duration::from_secs(20),
        "unbounded-domain exact counting must be bounded by the wall-clock \
             safety net, not run out the full sample cap; took {elapsed:?}"
    );
    assert!(
        !result.is_exact,
        "an infinite-model formula can never be reported as exact"
    );
    assert_eq!(result.status, CountStatus::LowerBoundCapped);
    assert!(result.capped);
    assert!(
        result.estimated_count > 0.0,
        "must still report genuinely-found models as a sound lower bound"
    );
}

#[test]
fn test_wall_clock_budget_override_parse() {
    // The value of NIXIE_MODEL_COUNT_WALL_CLOCK_BUDGET_MS as
    // `enumeration_wall_clock_budget` reads it, without touching the
    // process environment: whole milliseconds replace the default, and
    // an absent or unparseable value leaves the default in force.
    let default = DEFAULT_ENUMERATION_WALL_CLOCK_BUDGET;
    assert_eq!(wall_clock_budget_from_override(None), default);
    assert_eq!(
        wall_clock_budget_from_override(Some("200")),
        std::time::Duration::from_millis(200)
    );
    assert_eq!(
        wall_clock_budget_from_override(Some("0")),
        std::time::Duration::ZERO
    );
    assert_eq!(
        wall_clock_budget_from_override(Some("18446744073709551615")),
        std::time::Duration::from_millis(u64::MAX)
    );
    for unparseable in ["", " 200", "200ms", "-5", "1.5", "18446744073709551616"] {
        assert_eq!(
            wall_clock_budget_from_override(Some(unparseable)),
            default,
            "{unparseable:?}"
        );
    }
}
