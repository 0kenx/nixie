//! `tests`: tests for `sat_certify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn exhausted_quantifier_budget_cannot_be_skipped_by_certification() {
    let mut manager = TermManager::new();
    let int = manager.sorts.int_sort;
    let x = manager.mk_var("x", int);
    let name = var_spur(&manager, x);
    let body = manager.mk_true();
    let term = manager.mk_forall([("x", int)], body);
    let mut exhausted = QuantifiedFormula::new(term, smallvec::smallvec![(name, int)], body, true);
    exhausted.max_instantiations = 0;
    let model = CompletedModel::new();
    assert!(matches!(
        collect_fragment_instances(&[exhausted], &model, None, &mut manager, 64, 0),
        CertifyResult::NotEligible
    ));
}

/// The interned name of a `Var` term.
fn var_spur(m: &TermManager, v: TermId) -> Spur {
    match m.get(v).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        other => panic!("expected a variable, got {other:?}"),
    }
}

// ======== eu_walk (iterative fragment classification) ========
//
// `eu_walk` / `guard_cmp` / `arg_ok` used to be a three-way native
// recursion returning `bool`; it now runs as an obligation worklist on
// an explicit heap stack. These tests pin the classification verdicts
// (behavior preservation), deep-input survival on a small thread stack,
// and the `seen`-set bound on shared DAGs.

#[test]
fn eu_walk_semantic_pins() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let y = m.mk_var("y", int_sort);
    let c = m.mk_var("c", int_sort); // a declared constant, not bound
    let zero = m.mk_int(0);
    let five = m.mk_int(5);
    let vars: FxHashSet<Spur> = [var_spur(&m, x), var_spur(&m, y)].into_iter().collect();

    // x only as a UF argument: essentially uninterpreted.
    let f_x = m.mk_apply("f", [x], int_sort);
    let fx_ge = m.mk_ge(f_x, zero);
    assert!(strict_eu(fx_ge, &vars, &m));

    // A bare bound variable in a comparison is rejected outside a
    // guard, admitted inside one (var vs ground).
    let x_ge = m.mk_ge(x, zero);
    assert!(!strict_eu(x_ge, &vars, &m));
    assert!(premise_safe(x_ge, &vars, &m));

    // Guard against a ground declared constant.
    let x_le_c = m.mk_le(x, c);
    assert!(premise_safe(x_le_c, &vars, &m));
    assert!(!strict_eu(x_le_c, &vars, &m));

    // Var-vs-var guards: non-strict allowed, strict rejected.
    let x_le_y = m.mk_le(x, y);
    assert!(premise_safe(x_le_y, &vars, &m));
    let x_lt_y = m.mk_lt(x, y);
    assert!(!premise_safe(x_lt_y, &vars, &m));

    // Distinct rejects a bound operand, allows UF-read operands.
    let d_bound = m.mk_distinct([x, five]);
    assert!(!strict_eu(d_bound, &vars, &m));
    let d_ok = m.mk_distinct([f_x, five]);
    assert!(strict_eu(d_ok, &vars, &m));

    // Unhandled kinds (here: a nested quantifier) are conservatively
    // required to mention no bound variable at all.
    let z = m.mk_var("z", int_sort);
    let x_le_z = m.mk_le(x, z);
    let nested_bad = m.mk_forall([("z", int_sort)], x_le_z);
    assert!(!strict_eu(nested_bad, &vars, &m));
    let c_le_z = m.mk_le(c, z);
    let nested_ok = m.mk_forall([("z", int_sort)], c_le_z);
    assert!(strict_eu(nested_ok, &vars, &m));

    // Whole-body eligibility: guard => strictly-EU consequent.
    let fx_eq0 = m.mk_eq(f_x, zero);
    let good_body = m.mk_implies(x_le_c, fx_eq0);
    assert!(is_eu_eligible(good_body, &vars, &m));
    let bad_body = m.mk_implies(x_le_c, x_ge);
    assert!(!is_eu_eligible(bad_body, &vars, &m));
}

/// Deep-nesting regression: the classification must return on a 128 KiB
/// stack (returning at all is the proof; the verdicts pin behavior).
/// The old three-way recursion burned one native frame per level.
#[test]
fn eu_walk_deep_chains_return_on_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 12_500;

    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut m = TermManager::new();
            let int_sort = m.sorts.int_sort;
            let x = m.mk_var("x", int_sort);
            let one = m.mk_int(1);
            let mut chain = x;
            for _ in 0..DEPTH {
                chain = m.mk_sub(chain, one);
            }
            let bound: FxHashSet<Spur> = [var_spur(&m, x)].into_iter().collect();
            // x sits under `DEPTH` arithmetic nodes, not a UF: reject.
            assert!(!strict_eu(chain, &bound, &m));
            // With no bound variables the same chain is acceptable.
            let unbound: FxHashSet<Spur> = FxHashSet::default();
            assert!(strict_eu(chain, &unbound, &m));
            // A bound variable at the bottom of a deep Apply chain is a
            // legal UF-argument position: accept even though x is bound.
            let mut uf_chain = x;
            for _ in 0..DEPTH {
                uf_chain = m.mk_apply("f", [uf_chain], int_sort);
            }
            assert!(strict_eu(uf_chain, &bound, &m));
        })
        .expect("spawn eu_walk thread")
        .join()
        .expect("deep eu_walk must return, not overflow");
}

/// Shared-DAG regression: each level references its child twice (2^60
/// paths); the `seen` set must bound the walk to one visit per distinct
/// term.
#[test]
fn eu_walk_shared_dag_add_doubling_is_deduplicated() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let mut t = x;
    for _ in 0..60 {
        let prev = t;
        t = m.mk_add([prev, prev]);
        assert_ne!(t, prev, "doubling must build a fresh Add node");
    }
    let unbound: FxHashSet<Spur> = FxHashSet::default();
    assert!(strict_eu(t, &unbound, &m));
    let bound: FxHashSet<Spur> = [var_spur(&m, x)].into_iter().collect();
    assert!(!strict_eu(t, &bound, &m));
}

// ======== collect_guard_ground_terms (iterative guard scan) ========

#[test]
fn guard_grounds_pin_content_and_emission_order() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let k = m.mk_var("k", int_sort); // declared constant
    let vars: FxHashSet<Spur> = [var_spur(&m, x)].into_iter().collect();
    let five = m.mk_int(5);
    let three = m.mk_int(3);

    let le5 = m.mk_le(x, five); // x <= 5   -> contributes 5
    let eq_k = m.mk_eq(x, k);
    let ne_k = m.mk_not(eq_k); // x != k   -> contributes k
    let le3x = m.mk_le(three, x); // 3 <= x   -> contributes 3
    let guard = m.mk_and([le5, ne_k, le3x]);

    let mut out = Vec::new();
    collect_guard_ground_terms(guard, &vars, &m, &mut out);
    // Left-to-right emission order, exactly like the recursive version.
    assert_eq!(out, vec![five, k, three]);
}

/// Deep-nesting regression for the guard scan.  The connective
/// alternates per level so the `mk_and`/`mk_or` constructors cannot
/// flatten the spine (each splices only its own kind).
#[test]
fn guard_grounds_deep_alternating_chain_returns_on_small_stack() {
    // Stack and depth scale together (1 MiB/50k -> 128 KiB/6.25k): the
    // ~21 B-per-frame threshold is the pin, so never raise one alone.
    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut m = TermManager::new();
            let int_sort = m.sorts.int_sort;
            let x = m.mk_var("x", int_sort);
            let vars: FxHashSet<Spur> = [var_spur(&m, x)].into_iter().collect();
            const LEVELS: usize = 6_250;
            let c0 = m.mk_int(0);
            let mut consts = vec![c0];
            let mut guard = m.mk_le(x, c0);
            for i in 1..=LEVELS {
                let ci = m.mk_int(i as i64);
                consts.push(ci);
                let cmp = m.mk_le(x, ci);
                guard = if i % 2 == 0 {
                    m.mk_and([guard, cmp])
                } else {
                    m.mk_or([guard, cmp])
                };
            }
            let mut out = Vec::new();
            collect_guard_ground_terms(guard, &vars, &m, &mut out);
            // Deepest-leftmost first: the recursive emission order.
            assert_eq!(out, consts);
        })
        .expect("spawn guard-scan thread")
        .join()
        .expect("deep guard scan must return, not overflow");
}

/// Shared-DAG regression: alternating connectives with both operands
/// aliased give 2^60 paths to one comparison; the visited set must
/// bound the scan.  The consumer deduplicates ground terms per sort
/// bucket, so emitting the comparison's bound once is
/// behavior-preserving.
#[test]
fn guard_grounds_shared_dag_is_bounded_by_visited_set() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let vars: FxHashSet<Spur> = [var_spur(&m, x)].into_iter().collect();
    let seven = m.mk_int(7);
    let mut g = m.mk_le(x, seven);
    for i in 0..60 {
        let prev = g;
        g = if i % 2 == 0 {
            m.mk_or([prev, prev])
        } else {
            m.mk_and([prev, prev])
        };
        assert_ne!(g, prev, "doubling must build a fresh connective");
    }
    let mut out = Vec::new();
    collect_guard_ground_terms(g, &vars, &m, &mut out);
    assert_eq!(out, vec![seven]);
}
#[test]
fn negated_variable_relations_are_not_projection_preserving() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let vars = [var_spur(&m, x), var_spur(&m, y)].into_iter().collect();
    let eq = m.mk_eq(x, y);
    let le = m.mk_le(x, y);
    for relation in [eq, le] {
        assert!(premise_safe(relation, &vars, &m));
        let negated = m.mk_not(relation);
        assert!(!premise_safe(negated, &vars, &m));
        let both = m.mk_and([relation, negated]);
        assert!(!premise_safe(both, &vars, &m));
    }
}
