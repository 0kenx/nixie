//! `tests`: tests for `patterns`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_pattern_creation() {
    let pattern = Pattern::new(vec![TermId::new(1)]);
    assert_eq!(pattern.terms.len(), 1);
    assert_eq!(pattern.variables.len(), 0);
}

#[test]
fn test_pattern_type_equality() {
    assert_eq!(PatternType::SingleTerm, PatternType::SingleTerm);
    assert_ne!(PatternType::SingleTerm, PatternType::MultiPattern);
}

#[test]
fn test_pattern_generator_creation() {
    let generator = PatternGenerator::new();
    assert_eq!(generator.max_patterns, 10);
}

#[test]
fn test_multi_pattern_coordinator() {
    let mut coord = MultiPatternCoordinator::new();
    let manager = TermManager::new();
    coord.add_pattern_set(vec![], &manager);
    assert_eq!(coord.pattern_sets.len(), 1);
}

/// Regression test for the audit finding that `find_matches` always
/// returned an empty result because `match_cache` was read but never
/// populated. With a trigger `f(x)` and ground candidates `f(1)` and
/// `g(1)`, only `f(1)` (same function symbol) should match, binding `x`
/// to the integer literal `1`.
#[test]
fn test_audit_find_matches_populates_cache_and_matches_apply_trigger() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let trigger = manager.mk_apply("f", [x], int_sort);

    let one = manager.mk_int(1);
    let f_one = manager.mk_apply("f", [one], int_sort);
    let g_one = manager.mk_apply("g", [one], int_sort);

    let mut pattern = Pattern::new(vec![trigger]);
    pattern.extract_variables(&manager);
    assert_eq!(pattern.variables.len(), 1, "x should be a pattern variable");

    let mut coord = MultiPatternCoordinator::new();
    coord.add_pattern_set(vec![pattern], &manager);

    let ground_terms = [f_one, g_one];
    let matches = coord.find_matches(&ground_terms, &manager);

    assert_eq!(matches.len(), 1, "one pattern set should produce matches");
    assert_eq!(
        matches[0].matches.len(),
        1,
        "only f(1) should match the f(x) trigger, not g(1)"
    );
    assert_eq!(matches[0].matches[0].matched_term, f_one);

    // The bound variable `x` must be mapped to the literal `1`.
    let x_name = match manager.get(x).map(|t| t.kind.clone()) {
        Some(TermKind::Var(name)) => name,
        _ => panic!("x must be a Var term"),
    };
    assert_eq!(matches[0].matches[0].bindings.get(&x_name), Some(&one));

    // The match cache must now actually contain the populated entry
    // (this is the crux of the original bug: it was read but never
    // written).
    assert!(coord.match_cache.contains_key(&trigger));
    assert_eq!(coord.match_cache[&trigger].len(), 1);

    // A second call must reuse the cache rather than recomputing an
    // empty result.
    let matches_again = coord.find_matches(&ground_terms, &manager);
    assert_eq!(matches_again[0].matches.len(), 1);
}

#[test]
fn test_audit_find_matches_no_candidates_no_matches() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let trigger = manager.mk_apply("f", [x], int_sort);

    let mut pattern = Pattern::new(vec![trigger]);
    pattern.extract_variables(&manager);

    let mut coord = MultiPatternCoordinator::new();
    coord.add_pattern_set(vec![pattern], &manager);

    let matches = coord.find_matches(&[], &manager);
    assert!(matches.is_empty());
}

#[test]
fn test_pattern_equality() {
    let p1 = Pattern::new(vec![TermId::new(1)]);
    let p2 = Pattern::new(vec![TermId::new(1)]);
    assert_eq!(p1, p2);
}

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

/// All converted pattern walks must survive 12 500-deep terms on a
/// 128 KiB stack (the retired recursions overflowed) with pinned outputs.
#[test]
fn pattern_walks_survive_deep_terms_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", int_sort);
        let mut apply_chain = x;
        for _ in 0..DEPTH {
            apply_chain = m.mk_apply("f", [apply_chain], int_sort);
        }

        // extract_variables and count_function_symbols over the chain.
        let mut pattern = Pattern::new(vec![apply_chain]);
        pattern.extract_variables(&m);
        assert_eq!(pattern.variables.len(), 1, "x is under the Apply chain");
        assert_eq!(pattern.count_function_symbols(&m), DEPTH);

        // A deep boolean chain for the eq/arith/func collectors:
        // alternate And/Not so builder folding cannot collapse it.
        let zero = m.mk_int(0);
        let eq = m.mk_eq(x, zero);
        let lt = m.mk_lt(x, zero);
        let p_x = m.mk_apply("P", [x], bool_sort);
        let seed = m.mk_and([eq, lt, p_x]);
        let marker = m.mk_var("b", bool_sort);
        let mut bool_chain = seed;
        for _ in 0..DEPTH {
            let conj = m.mk_and([marker, bool_chain]);
            bool_chain = m.mk_not(conj);
        }

        let generator = PatternGenerator::new();
        assert_eq!(generator.collect_equalities(bool_chain, &m), vec![eq]);
        assert_eq!(generator.collect_arithmetic_terms(bool_chain, &m), vec![lt]);
        assert_eq!(
            generator.collect_function_applications(bool_chain, &m),
            vec![p_x]
        );

        // unify_trigger over a deep pattern/candidate pair.
        let seven = m.mk_int(7);
        let mut deep_pattern = x;
        let mut deep_candidate = seven;
        for _ in 0..DEPTH {
            deep_pattern = m.mk_apply("g", [deep_pattern], int_sort);
            deep_candidate = m.mk_apply("g", [deep_candidate], int_sort);
        }
        let x_name = match m.get(x).map(|t| &t.kind) {
            Some(TermKind::Var(n)) => *n,
            _ => panic!("x is a variable"),
        };
        let pattern_vars: FxHashSet<Spur> = core::iter::once(x_name).collect();
        let mut bindings = FxHashMap::default();
        assert!(unify_trigger(
            deep_pattern,
            deep_candidate,
            &pattern_vars,
            &m,
            &mut bindings
        ));
        assert_eq!(bindings.get(&x_name), Some(&seven));
    });
}

/// A doubling (pattern, candidate) DAG is exponential without the
/// visited-pair set; with it the unification must complete essentially
/// instantly.
#[test]
fn unify_trigger_handles_shared_dag_without_blowup() {
    const LEVELS: usize = 55;
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let seven = m.mk_int(7);

    let mut pattern = x;
    let mut candidate = seven;
    for _ in 0..LEVELS {
        pattern = m.mk_apply("g", [pattern, pattern], int_sort);
        candidate = m.mk_apply("g", [candidate, candidate], int_sort);
    }

    let x_name = match m.get(x).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("x is a variable"),
    };
    let pattern_vars: FxHashSet<Spur> = core::iter::once(x_name).collect();
    let mut bindings = FxHashMap::default();
    assert!(unify_trigger(
        pattern,
        candidate,
        &pattern_vars,
        &m,
        &mut bindings
    ));
    assert_eq!(bindings.get(&x_name), Some(&seven));

    // A conflicting occurrence must still be rejected: same doubling
    // pattern against a candidate whose two halves disagree at the leaf.
    let eight = m.mk_int(8);
    let mut left = seven;
    let mut right = eight;
    for _ in 0..(LEVELS - 1) {
        left = m.mk_apply("g", [left, left], int_sort);
        right = m.mk_apply("g", [right, right], int_sort);
    }
    let mismatched = m.mk_apply("g", [left, right], int_sort);
    let mut bindings = FxHashMap::default();
    assert!(!unify_trigger(
        pattern,
        mismatched,
        &pattern_vars,
        &m,
        &mut bindings
    ));
}

/// Function-application collection order is pre-order left-to-right;
/// pinned so the iterative conversion is proven behavior-preserving.
#[test]
fn collect_function_applications_preserves_preorder() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let g_x = m.mk_apply("g", [x], int_sort);
    let h_x = m.mk_apply("h", [x], int_sort);
    let f = m.mk_apply("f", [g_x, h_x], int_sort);

    let generator = PatternGenerator::new();
    assert_eq!(
        generator.collect_function_applications(f, &m),
        vec![f, g_x, h_x]
    );
}
