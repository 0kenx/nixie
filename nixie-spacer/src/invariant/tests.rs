//! `tests`: tests for `invariant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth for the deep-recursion test below.
///
/// The two are scaled together on purpose: what the test actually pins is
/// the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive flattener needs far more than
/// that per frame and still overflows, so the regression keeps every bit
/// of its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and` flattens its arguments, so a chain built with
/// `acc = mk_and([acc, atom])` is quadratic, and 50_000 levels cost tens
/// of GB of live terms. Never raise `DEEP_DEPTH` without raising
/// `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_invariant_config_default() {
    let config = InvariantConfig::default();
    assert_eq!(config.max_houdini_iterations, 100);
    assert!(config.use_linear_templates);
    assert!(config.use_octagon_templates);
}

#[test]
fn test_inference_stats_default() {
    let stats = InferenceStats::default();
    assert_eq!(stats.candidates_generated, 0);
    assert_eq!(stats.smt_queries, 0);
}

#[test]
fn test_candidate_creation() {
    let manager = TermManager::new();
    let formula = manager.mk_bool(true);
    let predicate_id = PredId::new(0);

    let candidate = Candidate {
        formula,
        source: CandidateSource::UserHint,
        predicate_id,
        variables: vec![],
        confidence: 0.5,
    };

    assert_eq!(candidate.confidence, 0.5);
    assert!(candidate.variables.is_empty());
}

#[test]
fn test_template_kind() {
    assert_eq!(TemplateKind::Linear, TemplateKind::Linear);
    assert_ne!(TemplateKind::Linear, TemplateKind::Octagon);
}

#[test]
fn test_inference_result_variants() {
    let success = InferenceResult::Success(FxHashMap::default());
    assert!(matches!(success, InferenceResult::Success(_)));

    let failed = InferenceResult::Failed("test".to_string());
    assert!(matches!(failed, InferenceResult::Failed(_)));
}

#[test]
fn test_invariant_inference_new() {
    let config = InvariantConfig::default();
    let inference = InvariantInference::new(config);
    assert!(inference.candidates.is_empty());
    assert!(inference.verified.is_empty());
}

#[test]
fn test_linear_templates() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    let tpl = templates::linear_templates(&[x, y], &mut manager);
    assert!(!tpl.is_empty());
    // Should have: x >= 0, x <= 0, y >= 0, y <= 0, x-y >= 0, x-y <= 0
    assert!(tpl.len() >= 6);
}

#[test]
fn test_octagon_templates() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    let tpl = templates::octagon_templates(&[x, y], &mut manager);
    assert!(!tpl.is_empty());
}

#[test]
fn test_inference_default() {
    let inference = InvariantInference::default();
    assert_eq!(inference.config.max_houdini_iterations, 100);
}

#[test]
fn test_chc_system_inference() {
    let mut manager = TermManager::new();
    let chc = ChcSystem::new();

    let mut inference = InvariantInference::default();
    let result = inference.infer(&chc, &mut manager);

    // Empty CHC should succeed with no invariants
    assert!(matches!(result, InferenceResult::Success(_)));
}

/// A deeply nested `And` body must be flattened without overflowing,
/// and every leaf constraint must still be collected in order.
#[test]
fn extract_body_constraints_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let zero = manager.mk_int(0);
            let first = manager.mk_var("v0", int_sort);
            let mut body = manager.mk_ge(first, zero);
            for i in 1..DEEP_DEPTH {
                let v = manager.mk_var(&format!("v{i}"), int_sort);
                let atom = manager.mk_ge(v, zero);
                body = manager.mk_and([body, atom]);
            }

            let engine = InvariantInference::default();
            let constraints = engine.extract_body_constraints(body, &manager);
            assert!(
                constraints.len() >= DEEP_DEPTH as usize,
                "every conjunct must be collected, got {}",
                constraints.len()
            );
        })
        .expect("thread spawn should succeed");
    handle
        .join()
        .expect("deep constraint extraction must return");
}

/// Order and classification of collected constraints are unchanged.
#[test]
fn extract_body_constraints_pins_order() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let a = manager.mk_ge(x, zero);
    let b = manager.mk_lt(y, zero);
    let inner = manager.mk_and([a, b]);
    let c = manager.mk_eq(x, y);
    let body = manager.mk_and([inner, c]);

    let engine = InvariantInference::default();
    let constraints = engine.extract_body_constraints(body, &manager);
    assert_eq!(constraints, vec![a, b, c]);
}

/// Variables occurring under operators the old enumeration skipped must
/// still be collected.
#[test]
fn collect_variables_sees_through_select() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let arr = manager.mk_var("a", array_sort);
    let idx = manager.mk_var("i", int_sort);
    let select = manager.mk_select(arr, idx);

    let engine = InvariantInference::default();
    let vars = engine.extract_variables(select, &manager);
    assert!(
        vars.contains(&arr) && vars.contains(&idx),
        "both the array and the index variable must be collected"
    );
}
