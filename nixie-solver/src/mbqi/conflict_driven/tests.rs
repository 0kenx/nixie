//! `tests`: tests for `conflict_driven`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// ======== Substitution regression tests ========
//
// `apply_substitution` used to be a local recursive walk whose `TermKind`
// whitelist ended in `_ => term`, so a bound variable under any unlisted
// kind survived into the supposedly ground instance. All four copies in
// this module now delegate to `crate::mbqi::macros::utils::substitute`.

/// A body whose only variable occurrence sits under a kind the old
/// whitelist missed must still be substituted.
#[test]
fn substitution_reaches_kinds_outside_the_old_whitelist() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let int_sort = m.sorts.int_sort;
    let bv8 = m.sorts.bitvec(8);

    let p = m.mk_var("p", bool_sort);
    let i = m.mk_var("i", int_sort);
    let b = m.mk_var("b", bv8);

    let p_name = match m.get(p).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("p is a variable"),
    };
    let i_name = match m.get(i).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("i is a variable"),
    };
    let b_name = match m.get(b).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("b is a variable"),
    };

    let truth = m.mk_true();
    let two = m.mk_int(2);
    let ones = m.mk_bitvec(1, 8);

    // Every one of these was returned unchanged by the old walk.
    let xor = m.mk_xor(p, truth);
    let distinct = m.mk_distinct([i, two]);
    let bv_lt = m.mk_bv_ult(b, ones);
    let implies = m.mk_implies(p, truth);
    let nested = m.mk_forall([("z", int_sort)], distinct);

    let mut subst: FxHashMap<Spur, TermId> = FxHashMap::default();
    subst.insert(p_name, truth);
    subst.insert(i_name, two);
    subst.insert(b_name, ones);

    let subject = ConflictDrivenInstantiator::default_config();
    for (label, term) in [
        ("xor", xor),
        ("distinct", distinct),
        ("bvult", bv_lt),
        ("implies", implies),
        ("nested forall", nested),
    ] {
        let result = subject.apply_substitution(term, &subst, &mut m);
        let free = m.free_vars_including_patterns(result);
        assert!(
            free.is_empty(),
            "{label}: substitution left free variables {free:?} in the result"
        );
    }
}
use nixie_core::interner::Key;

/// Run `f` on a dedicated 128 KiB stack: overflow aborts the process, so
/// returning at all is part of the assertion.
///
/// This stack and every depth below were scaled down together by a factor
/// of 8 (from 1 MiB / 100 000).  The pin is the ~10 bytes of stack per
/// nesting level, not the absolute depth, and the smaller pair keeps the
/// interned terms out of swap.  Never raise one without the other.
fn run_on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

/// Conflict analysis must survive a 12 500-deep conflict term on a tiny
/// stack (the old recursion overflowed), through the public entry point.
#[test]
fn conflict_analysis_survives_deep_terms_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut manager = TermManager::new();
        let int_sort = manager.sorts.int_sort;
        let forty_two = manager.mk_int(42);
        let mut chain = forty_two;
        for _ in 0..DEPTH {
            chain = manager.mk_apply("f", [chain], int_sort);
        }

        let mut cdqi = ConflictDrivenInstantiator::default_config();
        let model = CompletedModel::new();
        let result = cdqi.analyze_conflict(&[chain], &[], &model, &mut manager);
        assert!(result.is_empty(), "no quantifiers, so no instances");

        // The private symbol collector shares the same shape; exercise
        // it directly as well.
        let symbols = cdqi.collect_function_symbols(chain, &manager);
        assert_eq!(symbols.len(), 1, "only the symbol f occurs");
    });
}

/// Pin the exact traversal artifacts of `collect_conflict_terms` --
/// pre-order term order, ground values by sort, and conflict variables
/// -- so the iterative conversion is proven behavior-preserving.
#[test]
fn collect_conflict_terms_preserves_preorder_and_classification() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let cond = manager.mk_var("c", bool_sort);
    let a = manager.mk_var("a", int_sort);
    let forty_two = manager.mk_int(42);
    let ite = manager.mk_ite(cond, a, forty_two);

    let cdqi = ConflictDrivenInstantiator::default_config();
    let mut analysis = ConflictAnalysis {
        conflict_terms: Vec::new(),
        conflict_variables: FxHashSet::default(),
        ground_values: FxHashMap::default(),
        related_quantifiers: Vec::new(),
    };
    let mut visited = FxHashSet::default();
    cdqi.collect_conflict_terms(ite, &mut analysis, &mut visited, &manager);

    assert_eq!(
        analysis.conflict_terms,
        vec![ite, cond, a, forty_two],
        "pre-order, children left to right"
    );
    assert_eq!(
        analysis.conflict_variables.len(),
        2,
        "c and a are variables"
    );
    assert_eq!(
        analysis.ground_values.get(&int_sort).map(Vec::as_slice),
        Some(&[forty_two][..])
    );
}

#[test]
fn test_cdqi_creation() {
    let cdqi = ConflictDrivenInstantiator::default_config();
    assert_eq!(cdqi.generation(), 0);
    assert_eq!(cdqi.num_tracked(), 0);
}

#[test]
fn test_cdqi_config() {
    let config = CDQIConfig {
        max_instances_per_conflict: 5,
        relevance_decay: 0.9,
        ..Default::default()
    };
    let cdqi = ConflictDrivenInstantiator::new(config);
    assert_eq!(cdqi.config.max_instances_per_conflict, 5);
}

#[test]
fn test_tracked_instance_creation() {
    let tracked = TrackedInstance::new(TermId::new(1), FxHashMap::default(), TermId::new(2), 0);
    assert_eq!(tracked.relevance_score, 1.0);
    assert_eq!(tracked.conflict_count, 0);
}

#[test]
fn test_tracked_instance_bump() {
    let mut tracked = TrackedInstance::new(TermId::new(1), FxHashMap::default(), TermId::new(2), 0);
    tracked.bump_relevance(2.0, 1);
    assert_eq!(tracked.relevance_score, 3.0);
    assert_eq!(tracked.conflict_count, 1);
    assert_eq!(tracked.last_conflict_generation, 1);
}

#[test]
fn test_tracked_instance_decay() {
    let mut tracked = TrackedInstance::new(TermId::new(1), FxHashMap::default(), TermId::new(2), 0);
    tracked.bump_relevance(9.0, 1); // score = 10.0
    tracked.decay(0.5);
    assert!((tracked.relevance_score - 5.0).abs() < 1e-6);
}

#[test]
fn test_tracked_instance_to_instantiation() {
    let mut subst = FxHashMap::default();
    subst.insert(
        Spur::try_from_usize(1).expect("valid spur"),
        TermId::new(10),
    );
    let tracked = TrackedInstance::new(TermId::new(1), subst, TermId::new(2), 5);
    let inst = tracked.to_instantiation();
    assert_eq!(inst.quantifier, TermId::new(1));
    assert_eq!(inst.result, TermId::new(2));
    assert_eq!(inst.generation, 5);
    assert_eq!(inst.reason, InstantiationReason::Conflict);
}

#[test]
fn test_cdqi_analyze_empty_conflict() {
    let mut cdqi = ConflictDrivenInstantiator::default_config();
    let mut manager = TermManager::new();
    let model = CompletedModel::new();

    let result = cdqi.analyze_conflict(&[], &[], &model, &mut manager);
    assert!(result.is_empty());
    assert_eq!(cdqi.stats.conflicts_analyzed, 1);
}

#[test]
fn test_cdqi_generation_increments() {
    let mut cdqi = ConflictDrivenInstantiator::default_config();
    let mut manager = TermManager::new();
    let model = CompletedModel::new();

    let _ = cdqi.analyze_conflict(&[], &[], &model, &mut manager);
    assert_eq!(cdqi.generation(), 1);

    let _ = cdqi.analyze_conflict(&[], &[], &model, &mut manager);
    assert_eq!(cdqi.generation(), 2);
}

#[test]
fn test_cdqi_stats_tracking() {
    let mut cdqi = ConflictDrivenInstantiator::default_config();
    let mut manager = TermManager::new();
    let model = CompletedModel::new();

    for _ in 0..5 {
        let _ = cdqi.analyze_conflict(&[], &[], &model, &mut manager);
    }

    assert_eq!(cdqi.stats().conflicts_analyzed, 5);
    assert_eq!(cdqi.stats().decay_rounds, 5);
}

#[test]
fn test_cdqi_clear() {
    let mut cdqi = ConflictDrivenInstantiator::default_config();
    let mut manager = TermManager::new();
    let model = CompletedModel::new();

    let _ = cdqi.analyze_conflict(&[], &[], &model, &mut manager);
    assert_eq!(cdqi.generation(), 1);

    cdqi.clear();
    assert_eq!(cdqi.generation(), 0);
    assert_eq!(cdqi.num_tracked(), 0);
}

#[test]
fn test_cdqi_conflict_analysis_with_ground_terms() {
    let mut cdqi = ConflictDrivenInstantiator::default_config();
    let mut manager = TermManager::new();
    let model = CompletedModel::new();

    // Create some ground terms in the conflict
    let int_val = manager.mk_int(num_bigint::BigInt::from(42));
    let conflict = vec![int_val];

    let result = cdqi.analyze_conflict(&conflict, &[], &model, &mut manager);
    // No quantifiers, so no instances
    assert!(result.is_empty());
    assert_eq!(cdqi.stats.conflicts_analyzed, 1);
}

#[test]
fn test_cdqi_top_relevant_instances_empty() {
    let cdqi = ConflictDrivenInstantiator::default_config();
    let top = cdqi.top_relevant_instances(TermId::new(1), 5);
    assert!(top.is_empty());
}

#[test]
fn test_conflict_analysis_struct() {
    let analysis = ConflictAnalysis {
        conflict_terms: vec![TermId::new(1), TermId::new(2)],
        conflict_variables: FxHashSet::default(),
        ground_values: FxHashMap::default(),
        related_quantifiers: vec![TermId::new(10)],
    };
    assert_eq!(analysis.conflict_terms.len(), 2);
    assert_eq!(analysis.related_quantifiers.len(), 1);
}
