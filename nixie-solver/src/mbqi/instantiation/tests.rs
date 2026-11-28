//! `tests`: tests for `instantiation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// ======== Substitution regression tests ========
//
// `apply_substitution` used to be a local recursive walk whose `TermKind`
// whitelist ended in `_ => term`, so a bound variable under any unlisted
// kind survived into the supposedly ground instance. All four copies in
// this module now delegate to `crate::mbqi::macros::utils::substitute`.

/// Every instantiation the public [`InstantiationEngine::instantiate`]
/// emits must actually be an instance: ground, with the bound variable
/// replaced by the recorded witness.
///
/// This is the reproduction at the public boundary. For
/// `(forall ((x Bool)) (xor x (not x)))` the engine used to return two
/// instantiations -- one for `x := true`, one for `x := false` -- whose
/// `result` was the *quantifier body itself*, still containing `x` free,
/// because `Xor` was outside `apply_substitution`'s whitelist. Since a
/// declared constant and a bound variable share the `TermKind::Var`
/// representation, that lemma silently constrains whatever global constant
/// happens to be named `x`. `MBQIIntegration` feeds these results straight
/// into `all_instantiations` with no groundedness guard of its own.
#[test]
fn instantiation_engine_emits_only_real_instances() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let not_x = m.mk_not(x);
    let body = m.mk_xor(x, not_x);
    let q_term = m.mk_forall([("x", bool_sort)], body);
    let x_name = match m.get(x).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("x is a variable"),
    };
    let qf = QuantifiedFormula::new(
        q_term,
        core::iter::once((x_name, bool_sort)).collect(),
        body,
        true,
    );

    let model = CompletedModel::new();
    let mut engine = InstantiationEngine::new();
    let insts = engine.instantiate(&qf, &model, &mut m);

    assert!(
        !insts.is_empty(),
        "the Bool domain is enumerated, so instances are expected"
    );
    for inst in &insts {
        let free = m.free_vars_including_patterns(inst.result);
        assert!(
            free.is_empty(),
            "instantiation {:?} left {free:?} free -- not an instance",
            inst.substitution
        );
    }
}

/// The engine must refuse to instantiate an existential quantifier:
/// `body[t/x]` is not entailed by `(exists x. body)`. The identical
/// setup with `is_universal = true` (the test above) produces
/// instantiations, so the empty result here is the gate, not a vacuity.
#[test]
fn instantiation_engine_refuses_existential_quantifiers() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let not_x = m.mk_not(x);
    let body = m.mk_xor(x, not_x);
    let q_term = m.mk_exists([("x", bool_sort)], body);
    let x_name = match m.get(x).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("x is a variable"),
    };
    let qf = QuantifiedFormula::new(
        q_term,
        core::iter::once((x_name, bool_sort)).collect(),
        body,
        false,
    );

    let model = CompletedModel::new();
    let mut engine = InstantiationEngine::new();
    let insts = engine.instantiate(&qf, &model, &mut m);
    assert!(
        insts.is_empty(),
        "an existential must never be instantiated, got {insts:?}"
    );

    // The lower-level instantiators are public API too and carry the
    // same gate.
    let mut instantiator = QuantifierInstantiator::new();
    assert!(
        instantiator
            .instantiate_from_model(&qf, &model, &mut m)
            .is_empty()
    );
    assert!(
        instantiator
            .instantiate_from_conflict(&qf, &[], &model, &mut m)
            .is_empty()
    );
}

/// `InstantiationPattern::collect_vars` used to descend only
/// `Apply`/`Not`/`Neg`/`And`/`Or` and silently drop every other kind, so
/// variables under `Eq`, `Distinct`, bit-vector or arithmetic operators
/// were never counted and the variable-bearing pattern was discarded.
#[test]
fn pattern_collect_vars_sees_all_kinds_and_respects_binders() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let bv8 = m.sorts.bitvec(8);

    let i = m.mk_var("i", int_sort);
    let b = m.mk_var("b", bv8);
    let two = m.mk_int(2);
    let ones = m.mk_bitvec(1, 8);

    // Both kinds were outside the old whitelist.
    let distinct = m.mk_distinct([i, two]);
    let bv_lt = m.mk_bv_ult(b, ones);

    let mut pattern = InstantiationPattern::new(vec![distinct, bv_lt]);
    pattern.collect_vars(&m);
    assert_eq!(
        pattern.num_vars, 2,
        "i (under Distinct) and b (under BvUlt) must both be collected"
    );

    // A variable bound by a nested binder is not matchable from outside
    // and must not be collected; the free y must be.
    let z = m.mk_var("z", int_sort);
    let y = m.mk_var("y", int_sort);
    let p = m.mk_apply("P", [z, y], bool_sort);
    let nested = m.mk_forall([("z", int_sort)], p);
    let mut pattern = InstantiationPattern::new(vec![nested]);
    pattern.collect_vars(&m);
    let y_name = match m.get(y).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        _ => panic!("y is a variable"),
    };
    assert_eq!(pattern.num_vars, 1);
    assert!(pattern.vars.contains(&y_name));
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

/// The candidate and relevant-term collectors must survive 12 500-deep
/// terms on a tiny stack (the old recursion overflowed).
#[test]
fn collectors_survive_deep_terms_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let mut chain = x;
        for _ in 0..DEPTH {
            chain = m.mk_apply("f", [chain], int_sort);
        }

        let candidates = InstantiationPattern::collect_pattern_candidates(chain, &m);
        assert_eq!(
            candidates.len(),
            DEPTH,
            "every f-application is a candidate"
        );

        let instantiator = QuantifierInstantiator::new();
        let relevant = instantiator.extract_relevant_terms(&[chain], &m);
        // No ground values anywhere in the chain (x is a variable).
        assert!(relevant.is_empty());
    });
}

/// Candidate collection order is pre-order left-to-right; pinned so the
/// iterative conversion is proven behavior-preserving.
#[test]
fn candidate_collection_preserves_preorder() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let g_x = m.mk_apply("g", [x], int_sort);
    let h_x = m.mk_apply("h", [x], int_sort);
    let f = m.mk_apply("f", [g_x, h_x], int_sort);

    let candidates = InstantiationPattern::collect_pattern_candidates(f, &m);
    assert_eq!(candidates, vec![f, g_x, h_x]);
}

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

    let subject = QuantifierInstantiator::new();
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

#[test]
fn test_instantiation_context_creation() {
    let manager = TermManager::new();
    let ctx = InstantiationContext::new(manager);
    assert_eq!(ctx.generation, 0);
}

#[test]
fn test_instantiation_context_generation() {
    let manager = TermManager::new();
    let mut ctx = InstantiationContext::new(manager);
    ctx.next_generation();
    assert_eq!(ctx.generation, 1);
}

#[test]
fn test_instantiation_pattern_creation() {
    let pattern = InstantiationPattern::new(vec![TermId::new(1)]);
    assert_eq!(pattern.terms.len(), 1);
    assert_eq!(pattern.num_vars, 0);
}

#[test]
fn test_quantifier_instantiator_creation() {
    let inst = QuantifierInstantiator::new();
    assert_eq!(inst.stats.num_instantiation_attempts, 0);
}

#[test]
fn test_instantiation_key_equality() {
    let key1 = InstantiationKey {
        quantifier: TermId::new(1),
        binding: vec![(
            Spur::try_from_usize(1).expect("valid spur"),
            TermId::new(10),
        )],
    };
    let key2 = InstantiationKey {
        quantifier: TermId::new(1),
        binding: vec![(
            Spur::try_from_usize(1).expect("valid spur"),
            TermId::new(10),
        )],
    };
    assert_eq!(key1, key2);
}

#[test]
fn test_instantiation_engine_creation() {
    let engine = InstantiationEngine::new();
    assert_eq!(engine.stats.num_instantiations, 0);
}

#[test]
fn test_pattern_matcher_creation() {
    let matcher = PatternMatcher::new();
    assert_eq!(matcher.cache.len(), 0);
}

#[test]
fn test_enumerative_instantiator_creation() {
    let _enum_inst = EnumerativeInstantiator::new();
}
