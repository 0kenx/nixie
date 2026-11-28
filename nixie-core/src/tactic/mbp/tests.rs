//! `tests`: tests for `mbp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_model_basic() {
    let mut model = Model::new();
    let term = TermId::new(1);

    model.set_bool(term, true);
    assert_eq!(model.get_bool(term), Some(true));

    model.set_int(term, BigInt::from(42));
    assert_eq!(model.get_int(term), Some(&BigInt::from(42)));
}

#[test]
fn test_mbp_result() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();

    let result = MbpResult {
        formulas: vec![t, f],
        eliminated: vec![],
        remaining: vec![],
    };

    assert!(result.is_complete());
    let formula = result.to_formula(&mut manager);
    // Should be OR of true and false
    assert!(manager.get(formula).is_some());
}

#[test]
fn test_mbp_config_default() {
    let config = MbpConfig::default();
    assert_eq!(config.max_case_splits, 100);
    assert!(config.model_completion);
    assert!(config.simplify);
    assert_eq!(config.projector, ProjectorKind::Auto);
}

#[test]
fn test_mbp_engine_extract_literals() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let y = manager.mk_var("y", manager.sorts.bool_sort);
    let conj = manager.mk_and([x, y]);

    let engine = MbpEngine::new(&mut manager);
    let literals = engine.extract_literals(conj);

    assert_eq!(literals.len(), 2);
}

#[test]
fn test_mbp_engine_mentions_var() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let sum = manager.mk_add([x, y]);

    let x_name = manager.intern_str("x");
    let z_name = manager.intern_str("z");

    let engine = MbpEngine::new(&mut manager);

    assert!(engine.mentions_var(sum, x_name));
    assert!(!engine.mentions_var(sum, z_name));
}

#[test]
fn test_mbp_tactic_no_quantifier() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.bool_sort);

    let mut tactic = MbpTactic::new(&mut manager);
    let result = tactic.eliminate(x).expect("test operation should succeed");

    // No quantifier, should return unchanged
    assert_eq!(result, x);
}

// ======== TODO-940: nonlinear input must not be linear-projected ========

/// Regression: `mentions_var` used to end in `_ => false`, so it never
/// looked inside `Store`/`Select` (or any other unlisted kind) and
/// reported `false` for a literal that plainly mentions the variable.
/// The projectors read that `false` as "this literal is independent of
/// the variable being eliminated, keep it verbatim", which leaves the
/// supposedly-eliminated variable free in the projection.
#[test]
fn mentions_var_sees_through_array_and_other_unlisted_kinds() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);

    let a = manager.mk_var("a", array_sort);
    let x = manager.mk_var("x", int_sort);
    let v = manager.mk_int(7);
    let stored = manager.mk_store(a, x, v);
    let selected = manager.mk_select(stored, x);
    let distinct = manager.mk_distinct([x, v]);

    let x_name = manager.intern_str("x");
    let z_name = manager.intern_str("z");
    let engine = MbpEngine::new(&mut manager);

    assert!(engine.mentions_var(stored, x_name));
    assert!(engine.mentions_var(selected, x_name));
    assert!(engine.mentions_var(distinct, x_name));
    assert!(!engine.mentions_var(stored, z_name));
}

/// Same defect on the projector-selection side: an array operation buried
/// under an uninterpreted application used to be invisible, routing an
/// array formula to the arithmetic projector.
#[test]
fn contains_array_ops_sees_through_an_uninterpreted_application() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);

    let a = manager.mk_var("a", array_sort);
    let i = manager.mk_var("i", int_sort);
    let sel = manager.mk_select(a, i);
    let p = manager.mk_apply("P", [sel], bool_sort);

    let engine = MbpEngine::new(&mut manager);
    assert!(engine.contains_array_ops(p));
}

/// The predicate walks are iterative now: a chain far deeper than any
/// native stack could hold must simply return. Returning at all is the
/// assertion -- an overflow aborts the process.
#[test]
fn predicates_survive_a_deep_chain_on_a_tiny_stack() {
    const DEPTH: usize = 60_000;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let one = manager.mk_int(1);

            let mut chain = x;
            for _ in 0..DEPTH {
                chain = manager.mk_add([chain, one]);
            }

            let x_name = manager.intern_str("x");
            let engine = MbpEngine::new(&mut manager);
            (
                engine.mentions_var(chain, x_name),
                engine.contains_array_ops(chain),
                engine.contains_nonlinear_arith(chain),
            )
        })
        .expect("test thread must spawn");

    assert_eq!(handle.join().ok(), Some((true, false, false)));
}

#[test]
fn test_detect_projector_routes_nonlinear() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let three = manager.mk_int(3);
    let xy = manager.mk_mul([x, y]); // nonlinear x*y
    let nl = manager.mk_ge(xy, three); // x*y >= 3
    let x_name = manager.intern_str("x");

    let vars: FxHashSet<Spur> = [x_name].into_iter().collect();
    let engine = MbpEngine::new(&mut manager);
    assert_eq!(
        engine.detect_projector(nl, &vars),
        ProjectorKind::Nonlinear,
        "a formula containing x*y must route to the Nonlinear projector"
    );
}

#[test]
fn test_project_nonlinear_leaves_variable_uneliminated() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let three = manager.mk_int(3);
    let five = manager.mk_int(5);
    let xy = manager.mk_mul([x, y]); // nonlinear x*y
    let nl = manager.mk_ge(xy, three); // x*y >= 3
    let lin = manager.mk_le(x, five); // x <= 5
    let conj = manager.mk_and([nl, lin]);
    let x_name = manager.intern_str("x");

    let mut engine = MbpEngine::new(&mut manager);
    let model = Model::new();
    let result = engine
        .project(conj, &[x_name], &model)
        .expect("project must not error");

    // x occurs in the nonlinear literal x*y >= 3, so it must NOT be
    // reported as eliminated, and the projection cannot be complete.
    assert!(
        result.remaining.contains(&x_name),
        "x must remain (constrained by a nonlinear literal)"
    );
    assert!(!result.eliminated.contains(&x_name));
    assert!(!result.is_complete());

    // The nonlinear literal must be preserved verbatim (x still occurs).
    let out = result.formulas[0];
    assert!(
        engine.mentions_var(out, x_name),
        "the nonlinear literal mentioning x must be preserved, not dropped"
    );
}

#[test]
fn test_project_linear_still_eliminates() {
    // Guard against over-restriction: a genuinely linear variable must
    // still be eliminated.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let one = manager.mk_int(1);
    let five = manager.mk_int(5);
    let lower = manager.mk_ge(x, one); // x >= 1
    let upper = manager.mk_le(x, five); // x <= 5
    let conj = manager.mk_and([lower, upper]);
    let x_name = manager.intern_str("x");

    let mut engine = MbpEngine::new(&mut manager);
    let model = Model::new();
    let result = engine
        .project(conj, &[x_name], &model)
        .expect("project must not error");

    assert!(
        result.eliminated.contains(&x_name),
        "a linear variable with lower/upper bounds must be eliminated"
    );
    assert!(result.is_complete());
}
