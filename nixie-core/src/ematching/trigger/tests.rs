//! `tests`: tests for `trigger`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;
use crate::interner::Key;

fn setup() -> TermManager {
    TermManager::new()
}

#[test]
fn test_trigger_config_default() {
    let config = TriggerConfig::default();
    assert_eq!(config.max_patterns, 3);
    assert!(!config.allow_var_only);
    assert!(!config.allow_ground);
    assert_eq!(config.max_cost, 1000);
    assert!(config.prefer_single_pattern);
}

#[test]
fn test_trigger_generator_creation() {
    let generator = TriggerGenerator::new_default();
    assert_eq!(generator.stats.triggers_generated, 0);
}

#[test]
fn test_trigger_quality_ordering() {
    assert!(TriggerQuality::Excellent > TriggerQuality::Good);
    assert!(TriggerQuality::Good > TriggerQuality::Fair);
    assert!(TriggerQuality::Fair > TriggerQuality::Poor);
    assert!(TriggerQuality::Poor > TriggerQuality::Unusable);
}

#[test]
fn test_assess_quality() {
    let generator = TriggerGenerator::new_default();
    let all_vars: FxHashSet<Spur> =
        [Spur::try_from_usize(0).expect("test operation should succeed")]
            .iter()
            .copied()
            .collect();

    // Excellent: single pattern, low cost, covers all
    let q1 = generator.assess_quality(1, 30, &all_vars, 1);
    assert_eq!(q1, TriggerQuality::Excellent);

    // Good: single pattern, moderate cost
    let q2 = generator.assess_quality(1, 150, &all_vars, 1);
    assert_eq!(q2, TriggerQuality::Good);

    // Unusable: doesn't cover all variables
    let empty_vars: FxHashSet<Spur> = FxHashSet::default();
    let q3 = generator.assess_quality(1, 30, &empty_vars, 1);
    assert_eq!(q3, TriggerQuality::Unusable);
}

#[test]
fn test_generate_triggers_with_explicit_patterns() {
    let mut manager = setup();
    let mut generator = TriggerGenerator::new_default();

    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    // Create: forall x. P(f(x)) with explicit pattern f(x)
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let p_fx = manager.mk_apply("P", [f_x], bool_sort);

    let _x_name = manager.intern_str("x");
    let var_strs = vec![("x", int_sort)];
    let patterns: Vec<SmallVec<[TermId; 2]>> = vec![smallvec::smallvec![f_x]];

    let forall = manager.mk_forall_with_patterns(var_strs, p_fx, patterns);

    let triggers = generator
        .generate_triggers(forall, &manager)
        .expect("test operation should succeed");

    assert!(!triggers.is_empty());
    assert_eq!(triggers[0].patterns.len(), 1);
    assert_eq!(triggers[0].patterns[0], f_x);
}

#[test]
fn test_collect_candidates() {
    let mut manager = setup();
    let generator = TriggerGenerator::new_default();

    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    // Create term: P(f(x)) ∧ Q(g(x))
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let g_x = manager.mk_apply("g", [x], int_sort);
    let p_fx = manager.mk_apply("P", [f_x], bool_sort);
    let q_gx = manager.mk_apply("Q", [g_x], bool_sort);
    let body = manager.mk_and([p_fx, q_gx]);

    let x_name = manager.intern_str("x");
    let vars = vec![(x_name, int_sort)];

    let candidates = generator
        .collect_candidates(body, &vars, &manager)
        .expect("test operation should succeed");

    // Should find P(f(x)), Q(g(x)), f(x), g(x) as candidates
    assert!(!candidates.is_empty());
    assert!(candidates.contains(&f_x));
    assert!(candidates.contains(&g_x));
}

#[test]
fn test_estimate_cost() {
    let mut manager = setup();
    let generator = TriggerGenerator::new_default();

    let int_sort = manager.sorts.int_sort;

    // Variable should have moderate cost
    let x = manager.mk_var("x", int_sort);
    let cost_x = generator
        .estimate_cost(x, &manager)
        .expect("test operation should succeed");

    // Function application should have higher cost
    let f_x = manager.mk_apply("f", [x], int_sort);
    let cost_fx = generator
        .estimate_cost(f_x, &manager)
        .expect("test operation should succeed");

    assert!(cost_fx > cost_x);
}

#[test]
fn test_compute_depth() {
    let mut manager = setup();
    let generator = TriggerGenerator::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    // x: depth 1
    let depth1 = generator
        .compute_depth(x, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth1, 1);

    // f(x): depth 2
    let f_x = manager.mk_apply("f", [x], int_sort);
    let depth2 = generator
        .compute_depth(f_x, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth2, 2);

    // g(f(x)): depth 3
    let g_fx = manager.mk_apply("g", [f_x], int_sort);
    let depth3 = generator
        .compute_depth(g_fx, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth3, 3);
}
