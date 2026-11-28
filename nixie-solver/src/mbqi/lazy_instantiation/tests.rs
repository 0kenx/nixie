//! `tests`: tests for `lazy_instantiation`, kept in a file of their own so the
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

    let subject = LazyInstantiator::new();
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
use smallvec::SmallVec;

/// Run `f` to completion on a dedicated thread with a 128 KiB stack --
/// deliberately far smaller than the default main-thread stack. A stack
/// overflow aborts the whole process, so for the deep-nesting tests the
/// call *returning at all* is itself part of the assertion.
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

/// `TermDatabase::is_ground` used to classify every kind outside a small
/// whitelist as ground without looking at its children (`_ => true`),
/// and binders fell through the same arm. Pin the corrected behavior.
#[test]
fn term_database_is_ground_is_exhaustive_and_binder_aware() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let bv8 = m.sorts.bitvec(8);
    let db = TermDatabase::new();

    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let sum = m.mk_add([x, one]);
    assert!(
        !db.is_ground(sum, &m),
        "(+ x 1) is not ground; the old catch-all said it was"
    );

    let b = m.mk_var("b", bv8);
    let bv_one = m.mk_bitvec(1, 8);
    let bv_sum = m.mk_bv_add(b, bv_one);
    assert!(!db.is_ground(bv_sum, &m), "(bvadd b #x01) is not ground");

    let two = m.mk_int(2);
    assert!(db.is_ground(two, &m), "an integer literal is ground");

    // A closed forall is ground (previously true only by fall-through).
    let zero = m.mk_int(0);
    let gt = m.mk_gt(x, zero);
    let closed = m.mk_forall([("x", int_sort)], gt);
    assert!(
        db.is_ground(closed, &m),
        "(forall ((x Int)) (> x 0)) has no free variables"
    );

    // A forall with a free variable under it is NOT ground.
    let z = m.mk_var("z", int_sort);
    let p = m.mk_apply("P", [x, z], bool_sort);
    let open = m.mk_forall([("x", int_sort)], p);
    assert!(
        !db.is_ground(open, &m),
        "(forall ((x Int)) (P x z)) has z free"
    );
}

/// A variable-containing term must never enter the ground-term index, so
/// a pattern variable can never bind to it.
#[test]
fn match_pattern_only_matches_ground_terms() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let mut db = TermDatabase::new();

    let y = m.mk_var("y", int_sort);
    let one = m.mk_int(1);
    let non_ground = m.mk_add([y, one]);
    let ground = m.mk_int(42);
    db.add_term(non_ground, &m);
    db.add_term(ground, &m);

    // The pattern is a bare variable: it would match anything offered.
    let x = m.mk_var("x", int_sort);
    let matches = db.match_pattern(x, &m);
    assert_eq!(matches.len(), 1, "only the literal 42 is ground");
    assert_eq!(matches[0].term, ground);
}

/// The pattern matcher must survive a 12 500-deep pattern/term pair on a
/// 128 KiB stack (the old recursion overflowed) and still produce the
/// correct binding.
#[test]
fn try_match_survives_deep_patterns_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let seven = m.mk_int(7);

        let mut pattern = x;
        let mut term = seven;
        for _ in 0..DEPTH {
            pattern = m.mk_apply("f", [pattern], int_sort);
            term = m.mk_apply("f", [term], int_sort);
        }

        let db = TermDatabase::new();
        let binding = db
            .try_match(pattern, term, &m)
            .expect("the deep pattern must match the deep term");
        let x_name = match m.get(x).map(|t| &t.kind) {
            Some(TermKind::Var(n)) => *n,
            _ => panic!("x is a variable"),
        };
        assert_eq!(binding.get(&x_name), Some(&seven));

        // And a mismatch deep inside must be detected, not overflowed
        // on: a constant-leaf pattern against a different constant leaf.
        let eight = m.mk_int(8);
        let mut const_pattern = seven;
        let mut wrong = eight;
        for _ in 0..DEPTH {
            const_pattern = m.mk_apply("f", [const_pattern], int_sort);
            wrong = m.mk_apply("f", [wrong], int_sort);
        }
        assert!(db.try_match(const_pattern, wrong, &m).is_none());
    });
}

/// A doubling (pattern, term) DAG is exponential without the
/// visited-pair set; with it the match must complete essentially
/// instantly.
#[test]
fn try_match_handles_shared_dag_without_blowup() {
    const LEVELS: usize = 55;
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let seven = m.mk_int(7);

    let mut pattern = x;
    let mut term = seven;
    for _ in 0..LEVELS {
        pattern = m.mk_apply("g", [pattern, pattern], int_sort);
        term = m.mk_apply("g", [term, term], int_sort);
    }

    let db = TermDatabase::new();
    let binding = db
        .try_match(pattern, term, &m)
        .expect("the doubling DAGs must match");
    let x_name = match m.get(x).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("x is a variable"),
    };
    assert_eq!(binding.get(&x_name), Some(&seven));
}

/// `term_size` (cost heuristic) must survive deep propositional nesting
/// on a tiny stack and keep counting each distinct shared node once.
#[test]
fn term_size_survives_deep_nesting_and_counts_shared_nodes_once() {
    const DEPTH: usize = 12_500;
    let size = run_on_small_stack(|| {
        let mut m = TermManager::new();
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("p", bool_sort);
        let y = m.mk_var("q", bool_sort);
        // Alternate And/Not so neither `mk_and` flattening nor
        // `mk_not` double-negation folding can collapse the chain.
        let mut chain = y;
        for _ in 0..DEPTH {
            let conj = m.mk_and([x, chain]);
            chain = m.mk_not(conj);
        }
        let inst = LazyInstantiator::new();
        inst.term_size(chain, &m)
    });
    // Each level adds one And and one Not; x and y are counted once.
    assert_eq!(size, 2 * DEPTH + 2);
}

/// The lazy instantiator must never instantiate an existential:
/// `body[t/x]` is not entailed by `(exists x. body)`. The same setup
/// with a universal quantifier does produce instantiations, so the
/// empty result for the existential is the gate, not a vacuity.
#[test]
fn lazy_instantiator_skips_existential_quantifiers() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let x_name = match m.get(x).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("x is a variable"),
    };
    let body = x;
    let forall = m.mk_forall([("x", bool_sort)], body);
    let exists = m.mk_exists([("x", bool_sort)], body);
    let vars: SmallVec<[(Spur, SortId); 4]> = core::iter::once((x_name, bool_sort)).collect();
    let universal = QuantifiedFormula::new(forall, vars.clone(), body, true);
    let existential = QuantifiedFormula::new(exists, vars, body, false);
    let model = CompletedModel::new();

    for strategy in [
        LazyStrategy::Eager,
        LazyStrategy::OnDemand,
        LazyStrategy::CostGuided,
        LazyStrategy::Incremental,
    ] {
        let mut inst = LazyInstantiator::with_strategy(strategy);
        let from_universal = inst.process(core::slice::from_ref(&universal), &model, &mut m, 16);
        assert!(
            !from_universal.is_empty(),
            "{strategy:?}: the universal Bool quantifier must instantiate"
        );

        let mut inst = LazyInstantiator::with_strategy(strategy);
        let from_existential =
            inst.process(core::slice::from_ref(&existential), &model, &mut m, 16);
        assert!(
            from_existential.is_empty(),
            "{strategy:?}: an existential must never be instantiated"
        );
    }
}

#[test]
fn test_lazy_strategy_equality() {
    assert_eq!(LazyStrategy::Eager, LazyStrategy::Eager);
    assert_ne!(LazyStrategy::Eager, LazyStrategy::OnDemand);
}

#[test]
fn test_matching_context_creation() {
    let ctx = MatchingContext::new();
    assert_eq!(ctx.match_cache.len(), 0);
}

#[test]
fn test_egraph_creation() {
    let egraph = EGraph::new();
    assert_eq!(egraph.classes.len(), 0);
}

#[test]
fn test_egraph_find() {
    let mut egraph = EGraph::new();
    let term = TermId::new(1);
    let manager = TermManager::new();
    egraph.add_term(term, &manager);
    assert_eq!(egraph.find(term), term);
}

#[test]
fn test_egraph_merge() {
    let mut egraph = EGraph::new();
    let manager = TermManager::new();
    let term1 = TermId::new(1);
    let term2 = TermId::new(2);
    egraph.add_term(term1, &manager);
    egraph.add_term(term2, &manager);
    egraph.merge(term1, term2);
    assert_eq!(egraph.find(term1), egraph.find(term2));
}

#[test]
fn test_term_database_creation() {
    let db = TermDatabase::new();
    assert_eq!(db.ground_terms.len(), 0);
}

#[test]
fn test_match_creation() {
    let m = Match::new(TermId::new(1), TermId::new(2), FxHashMap::default());
    assert_eq!(m.pattern, TermId::new(1));
    assert_eq!(m.term, TermId::new(2));
}

#[test]
fn test_lazy_instantiator_creation() {
    let inst = LazyInstantiator::new();
    assert_eq!(inst.strategy, LazyStrategy::OnDemand);
}

#[test]
fn test_lazy_instantiator_with_strategy() {
    let inst = LazyInstantiator::with_strategy(LazyStrategy::CostGuided);
    assert_eq!(inst.strategy, LazyStrategy::CostGuided);
}

#[test]
fn test_relevance_tracker_creation() {
    let tracker = RelevanceTracker::new();
    assert!(!tracker.is_relevant(TermId::new(1)));
}

#[test]
fn test_relevance_tracker_mark() {
    let mut tracker = RelevanceTracker::new();
    let term = TermId::new(1);
    tracker.mark_relevant(term);
    assert!(tracker.is_relevant(term));
}

#[test]
fn test_scored_instantiation_ordering() {
    let q1 = QuantifiedFormula::new(TermId::new(1), SmallVec::new(), TermId::new(2), true);
    let q2 = QuantifiedFormula::new(TermId::new(3), SmallVec::new(), TermId::new(4), true);

    let s1 = ScoredInstantiation {
        quantifier: q1,
        score: 1.0,
    };
    let s2 = ScoredInstantiation {
        quantifier: q2,
        score: 2.0,
    };

    // Lower score should be higher priority
    assert!(s1 > s2);
}
