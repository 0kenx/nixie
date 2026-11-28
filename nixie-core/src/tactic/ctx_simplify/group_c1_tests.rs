//! `group_c1_tests`: tests for `ctx_simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// `simplify_with_assignments` is driven by an explicit heap stack now.
/// A formula far deeper than any native stack could hold must simply
/// return -- an overflow would abort the process, so returning at all is
/// the assertion.
///
/// The converted walk is exercised directly via `simplify_with_context`
/// rather than through `apply_mut`: the latter re-runs the whole pass up
/// to `max_iterations` times, which multiplies the cost by ten.
///
/// Depth is 8 000 rather than the usual 60 000-100 000 because this
/// tactic normalizes *every* rebuilt node through `TermManager::simplify`,
/// making one pass quadratic in nesting depth for reasons that have
/// nothing to do with recursion (60 000 takes minutes). 8 000 is still
/// far past the depth at which the previous native recursion aborted on a
/// 1 MiB stack -- its frames carried a cloned `TermKind` plus a
/// `SmallVec` and a cloned assignment map per level -- so it exercises
/// exactly the property under test.
#[test]
fn contextual_simplification_survives_a_deep_formula_on_a_tiny_stack() {
    const DEPTH: usize = 8_000;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let bool_sort = manager.sorts.bool_sort;
            let p = manager.mk_var("p", bool_sort);

            // `Not(Or(current, q_i))` per level, with a distinct `q_i` so
            // nothing folds. `Or` is used rather than `And` because only
            // `And`/`Implies` extend the assignment context, and this
            // test is about recursion depth, not context size.
            let mut current = p;
            for i in 0..DEPTH {
                let q = manager.mk_var(&format!("q{i}"), bool_sort);
                let disj = manager.mk_or([current, q]);
                current = manager.mk_not(disj);
            }

            let mut tactic = CtxSolverSimplifyTactic::new(&mut manager);
            let simplified = tactic.simplify_with_context(current);
            // The formula has no contextual redundancy, so it must come
            // back unchanged rather than truncated.
            simplified == current
        })
        .expect("test thread must spawn");

    assert_eq!(handle.join().ok(), Some(true));
}

/// `evaluate_condition` unwinds `Not` chains iteratively and must report
/// the right parity. The chain is built through `TermManager`, which may
/// fold double negations, so the expectation is derived from the term the
/// manager actually produced rather than from the loop count.
#[test]
fn evaluate_condition_unwinds_long_not_chains() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let p = manager.mk_var("p", bool_sort);

    let mut assignments = FxHashMap::default();
    assignments.insert(p, true);

    let mut current = p;
    for _ in 0..10_001 {
        current = manager.mk_not(current);
    }

    // Read the final term structurally to derive the expected answer.
    let mut probe = current;
    let mut negated = false;
    while let Some(TermKind::Not(inner)) = manager.get(probe).map(|t| t.kind.clone()) {
        probe = inner;
        negated = !negated;
    }
    let expected = (probe == p).then_some(!negated);

    assert_eq!(
        evaluate_condition(current, &assignments, &manager),
        expected
    );
}

/// The memo key interns the assignment set itself. Two *different*
/// contexts must therefore never share a cache entry -- the previous
/// 64-bit `assignment_fingerprint` digest could alias them and hand back
/// a term simplified under facts that do not hold.
#[test]
fn context_ids_are_injective() {
    let mut state = CtxSimplifyState::default();

    let a = TermId::new(1);
    let b = TermId::new(2);

    let mut ctx_a = FxHashMap::default();
    ctx_a.insert(a, true);
    let mut ctx_b = FxHashMap::default();
    ctx_b.insert(a, false);
    let mut ctx_c = FxHashMap::default();
    ctx_c.insert(a, true);
    ctx_c.insert(b, true);
    // Same contents, different insertion order: must intern equal.
    let mut ctx_c2 = FxHashMap::default();
    ctx_c2.insert(b, true);
    ctx_c2.insert(a, true);

    let ids = [
        state.intern(&Rc::new(ctx_a)),
        state.intern(&Rc::new(ctx_b)),
        state.intern(&Rc::new(ctx_c)),
    ];
    assert_ne!(ids[0], ids[1], "opposite polarities must not share an id");
    assert_ne!(ids[0], ids[2], "a superset must not share an id");
    assert_ne!(ids[1], ids[2]);
    assert_eq!(
        state.intern(&Rc::new(ctx_c2)),
        ids[2],
        "order must not affect the interned identity"
    );
}
