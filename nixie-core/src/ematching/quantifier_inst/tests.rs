//! `tests`: tests for `quantifier_inst`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_config_default() {
    let config = EmatchConfig::default();
    assert_eq!(config.max_instances_per_round, 1000);
}

#[test]
fn test_match_round_no_quantifiers() {
    let mut engine = EmatchEngine::new(EmatchConfig::default());
    let mut manager = TermManager::new();
    let result = engine.match_round(&mut manager);
    assert!(result.is_ok());
    assert!(result.is_ok_and(|v| v.is_empty()));
}

#[test]
fn test_match_round_simple_pattern() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    // Create ground terms: f(a) and f(b)
    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);
    let f_a = manager.mk_apply("f", [a], int_sort);
    let _f_b = manager.mk_apply("f", [b], int_sort);

    // Create pattern: f(x) where x is bound
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let p_fx = manager.mk_apply("P", [f_x], bool_sort);

    let x_name = manager.intern_str("x");
    let covered_vars: FxHashSet<Spur> = [x_name].into_iter().collect();
    let trigger = Trigger {
        patterns: smallvec::smallvec![f_x],
        quality: crate::ematching::trigger::TriggerQuality::Excellent,
        cost: 15,
        covered_vars,
    };

    let patterns: Vec<smallvec::SmallVec<[TermId; 2]>> = vec![smallvec::smallvec![f_x]];
    let forall = manager.mk_forall_with_patterns(vec![("x", int_sort)], p_fx, patterns);

    let mut engine = EmatchEngine::new(EmatchConfig::default());
    engine
        .register_quantifier(forall, vec![trigger], &mut manager)
        .expect("register should succeed");

    let result = engine
        .match_round(&mut manager)
        .expect("match_round should succeed");

    // Should find matches for f(a), f(b), and f(x) itself (pattern term is also
    // in the TermManager, so x binds to the var term x as well). In a full solver,
    // pattern terms would be excluded from the ground term pool; here we accept
    // all syntactic matches.
    assert!(
        result.len() >= 2,
        "expected at least 2 matches, got {}",
        result.len()
    );
    let _ = f_a; // used above
}

#[test]
fn test_deduplication() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let _f_a = manager.mk_apply("f", [a], int_sort);

    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let p_fx = manager.mk_apply("P", [f_x], bool_sort);

    let x_name = manager.intern_str("x");
    let covered_vars: FxHashSet<Spur> = [x_name].into_iter().collect();
    let trigger = Trigger {
        patterns: smallvec::smallvec![f_x],
        quality: crate::ematching::trigger::TriggerQuality::Excellent,
        cost: 15,
        covered_vars,
    };

    let patterns: Vec<smallvec::SmallVec<[TermId; 2]>> = vec![smallvec::smallvec![f_x]];
    let forall = manager.mk_forall_with_patterns(vec![("x", int_sort)], p_fx, patterns);

    let mut engine = EmatchEngine::new(EmatchConfig::default());
    engine
        .register_quantifier(forall, vec![trigger], &mut manager)
        .expect("register should succeed");

    let result1 = engine.match_round(&mut manager).expect("round 1");
    let count1 = result1.len();
    assert!(count1 > 0);

    // Second round should produce 0 new results due to dedup
    let result2 = engine.match_round(&mut manager).expect("round 2");
    assert_eq!(
        result2.len(),
        0,
        "second round should produce no new instances due to dedup"
    );
    assert!(engine.stats().deduplicated > 0);
}

#[test]
fn test_instantiation_cache() {
    let mut manager = TermManager::new();
    let mut cache = InstantiationCache::default();

    let x_name = manager.intern_str("x");
    let five = manager.mk_int(5);
    let quant_id = TermId::new(100);

    let mut subst = Substitution::new();
    subst.insert(x_name, five);

    assert!(cache.insert_if_new(quant_id, &subst));
    assert!(!cache.insert_if_new(quant_id, &subst));
}

#[test]
fn test_match_term_variable_binding() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(match_term(x, five, &bound_vars, &mut subst, &manager));
    assert_eq!(subst.get(&x_name), Some(five));
}

#[test]
fn test_match_term_consistent_binding() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Pattern f(x, x) -- x must bind to the same thing both times
    let x = manager.mk_var("x", int_sort);
    let f_xx = manager.mk_apply("f", [x, x], int_sort);

    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);

    // f(a, a) should match
    let f_aa = manager.mk_apply("f", [a, a], int_sort);
    // f(a, b) should not match (x can't be both a and b)
    let f_ab = manager.mk_apply("f", [a, b], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst1 = Substitution::new();
    assert!(match_term(f_xx, f_aa, &bound_vars, &mut subst1, &manager));

    let mut subst2 = Substitution::new();
    assert!(!match_term(f_xx, f_ab, &bound_vars, &mut subst2, &manager));
}

#[test]
fn test_nested_pattern_matching() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Pattern: f(g(x))
    let x = manager.mk_var("x", int_sort);
    let g_x = manager.mk_apply("g", [x], int_sort);
    let f_gx = manager.mk_apply("f", [g_x], int_sort);

    // Ground: f(g(5))
    let five = manager.mk_int(5);
    let g_5 = manager.mk_apply("g", [five], int_sort);
    let f_g5 = manager.mk_apply("f", [g_5], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(match_term(f_gx, f_g5, &bound_vars, &mut subst, &manager));
    assert_eq!(subst.get(&x_name), Some(five));
}

#[test]
fn test_top_level_shape_filtering() {
    let s1 = TopLevelShape::Eq;
    let s2 = TopLevelShape::Lt;
    let s3 = TopLevelShape::Eq;
    let sv = TopLevelShape::Variable;

    assert!(s1.compatible_with(&s3));
    assert!(!s1.compatible_with(&s2));
    assert!(sv.compatible_with(&s1)); // variable matches anything
}

// ======== Regression pins for the explicit-machine rewrite ========

/// A pattern and a candidate far deeper than any native stack could
/// carry: the retired lockstep recursion spent one frame per level and
/// aborted the process here.
#[test]
fn test_match_term_deeply_nested() {
    let worker = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;

            let depth = 50_000;

            // Pattern: g(g(...g(x)...))
            let x = manager.mk_var("x", int_sort);
            let mut pattern = x;
            for _ in 0..depth {
                pattern = manager.mk_apply("g", [pattern], int_sort);
            }

            // Candidate: g(g(...g(5)...))
            let five = manager.mk_int(5);
            let mut candidate = five;
            for _ in 0..depth {
                candidate = manager.mk_apply("g", [candidate], int_sort);
            }

            let x_name = manager.intern_str("x");
            let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

            let mut subst = Substitution::new();
            assert!(match_term(
                pattern,
                candidate,
                &bound_vars,
                &mut subst,
                &manager
            ));
            assert_eq!(subst.get(&x_name), Some(five));
        })
        .expect("spawning the deep-match worker should succeed");

    worker.join().expect("deep matching must not overflow");
}

/// A failed match must hand the caller's substitution back untouched.
/// The retired recursion threaded one `&mut Substitution` through its
/// `&&` chains and left the failed branch's partial bindings behind.
#[test]
fn test_match_term_failure_leaves_no_bindings() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);
    let c = manager.mk_apply("c", core::iter::empty::<TermId>(), int_sort);

    // Pattern f(x, a) vs candidate f(b, c): x binds to b, then a vs c
    // refutes the match.
    let pattern = manager.mk_apply("f", [x, a], int_sort);
    let candidate = manager.mk_apply("f", [b, c], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(!match_term(
        pattern,
        candidate,
        &bound_vars,
        &mut subst,
        &manager
    ));
    assert!(
        subst.is_empty(),
        "a failed match must not leak the bindings it made: {subst}"
    );
}

/// Bindings the caller supplied before the match (e.g. carried over from
/// an earlier pattern of a multi-pattern trigger) must survive a failure
/// unchanged -- the undo trail only removes what this match added.
#[test]
fn test_match_term_failure_preserves_caller_bindings() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);
    let c = manager.mk_apply("c", core::iter::empty::<TermId>(), int_sort);

    let pattern = manager.mk_apply("f", [x, a], int_sort);
    let candidate = manager.mk_apply("f", [b, c], int_sort);

    let x_name = manager.intern_str("x");
    let y_name = manager.intern_str("y");
    let bound_vars: FxHashSet<Spur> = [x_name, y_name].into_iter().collect();

    let mut subst = Substitution::new();
    subst.insert(y_name, a);

    assert!(!match_term(
        pattern,
        candidate,
        &bound_vars,
        &mut subst,
        &manager
    ));
    assert_eq!(subst.get(&y_name), Some(a));
    assert_eq!(subst.len(), 1);
}

/// Backtracking across siblings: the equality's written orientation
/// succeeds locally but conflicts with a goal *outside* the equality
/// node, and the machine must rewind into the swapped orientation.
///
/// Pattern `f((= x y), x)` against candidate `f((= p q), q)`:
/// orientation 1 binds `x := p, y := q`, and then the sibling goal
/// `x` vs `q` fails; the alternative binds `x := q, y := p`, under which
/// the sibling succeeds. The retired recursion tried only orientation 1
/// and reported no match.
#[test]
fn test_match_term_backtracks_across_siblings() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    // Created in this order so that `mk_eq`'s TermId-order
    // canonicalisation keeps the operands as written.
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let p = manager.mk_apply("p", core::iter::empty::<TermId>(), int_sort);
    let q = manager.mk_apply("q", core::iter::empty::<TermId>(), int_sort);

    let eq_xy = manager.mk_eq(x, y);
    let eq_pq = manager.mk_eq(p, q);
    let pattern = manager.mk_apply("f", [eq_xy, x], bool_sort);
    let candidate = manager.mk_apply("f", [eq_pq, q], bool_sort);

    let x_name = manager.intern_str("x");
    let y_name = manager.intern_str("y");
    let bound_vars: FxHashSet<Spur> = [x_name, y_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(
        match_term(pattern, candidate, &bound_vars, &mut subst, &manager),
        "the swapped equality orientation must be reachable by backtracking"
    );
    assert_eq!(subst.get(&x_name), Some(q));
    assert_eq!(subst.get(&y_name), Some(p));
}

/// Equality is symmetric, so a trigger written one way round matches a
/// ground equality written the other way round.
#[test]
fn test_match_term_eq_orientation() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);

    let pattern = manager.mk_eq(x, a);
    let candidate = manager.mk_eq(a, b);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(match_term(
        pattern,
        candidate,
        &bound_vars,
        &mut subst,
        &manager
    ));
    assert_eq!(subst.get(&x_name), Some(b));
}

/// A shared subterm appearing under two different parents is matched
/// independently in each position, with the binding made in the first
/// constraining the second.
#[test]
fn test_match_term_shared_subpattern_stays_consistent() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let g_x = manager.mk_apply("g", [x], int_sort);
    let pattern = manager.mk_apply("f", [g_x, g_x], int_sort);

    let a = manager.mk_apply("a", core::iter::empty::<TermId>(), int_sort);
    let b = manager.mk_apply("b", core::iter::empty::<TermId>(), int_sort);
    let g_a = manager.mk_apply("g", [a], int_sort);
    let g_b = manager.mk_apply("g", [b], int_sort);

    let matching = manager.mk_apply("f", [g_a, g_a], int_sort);
    let conflicting = manager.mk_apply("f", [g_a, g_b], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars: FxHashSet<Spur> = [x_name].into_iter().collect();

    let mut subst = Substitution::new();
    assert!(match_term(
        pattern,
        matching,
        &bound_vars,
        &mut subst,
        &manager
    ));
    assert_eq!(subst.get(&x_name), Some(a));

    let mut clash = Substitution::new();
    assert!(!match_term(
        pattern,
        conflicting,
        &bound_vars,
        &mut clash,
        &manager
    ));
    assert!(clash.is_empty());
}
