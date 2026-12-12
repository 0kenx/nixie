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

// ======== #207: Model-guided LRA (Loos–Weispfenning) & LIA (Cooper) soundness ========

/// Verify the three MBP soundness obligations on a single `(formula, model)` pair
/// for integer variables over bounded enumeration:
/// 1. `M ⊨ ψ` (projection holds in the model),
/// 2. `ψ` mentions no eliminated variable,
/// 3. For every assignment to free variables in `free_range`, `ψ(Y) ⇒ ∃X ∈ witness_range. φ(X, Y)`.
fn assert_lia_mbp_sound(
    tm: &mut TermManager,
    formula: TermId,
    elim_vars: &[TermId],
    free_vars: &[TermId],
    model: &Model,
    free_range: core::ops::RangeInclusive<i64>,
    witness_range: core::ops::RangeInclusive<i64>,
) -> TermId {
    let spurs: Vec<Spur> = elim_vars
        .iter()
        .map(|&v| match tm.get(v).map(|t| &t.kind) {
            Some(TermKind::Var(s)) => *s,
            _ => panic!("expected variable"),
        })
        .collect();

    let result = {
        let mut engine = MbpEngine::new(tm);
        engine
            .project(formula, &spurs, model)
            .expect("project must succeed")
    };
    assert!(
        result.is_complete(),
        "expected complete LIA projection, remaining: {:?}",
        result.remaining
    );
    let projected = result.to_formula(tm);

    // Obligation 1: no eliminated variable occurs in `projected`.
    {
        let engine = MbpEngine::new(tm);
        for &s in &spurs {
            assert!(
                !engine.mentions_var(projected, s),
                "projected formula still mentions eliminated variable"
            );
        }
    }

    // Obligation 2: `M ⊨ projected`.
    let mut memo = FxHashMap::default();
    assert_eq!(
        eval::eval_term(projected, tm, model, &mut memo),
        Some(eval::EvalVal::Bool(true)),
        "projection must hold in the guiding model"
    );

    // Obligation 3: semantic implication `ψ(Y) ⇒ ∃X. φ(X, Y)` by exhaustive
    // grid check over `free_range`.
    assert!(free_vars.len() <= 2, "helper supports up to 2 free vars");
    assert!(elim_vars.len() <= 2, "helper supports up to 2 elim vars");
    let mut free_tuples: Vec<Vec<i64>> = vec![vec![]];
    for _ in free_vars {
        let mut next = Vec::new();
        for prefix in &free_tuples {
            for val in free_range.clone() {
                let mut row = prefix.clone();
                row.push(val);
                next.push(row);
            }
        }
        free_tuples = next;
    }

    for free_vals in &free_tuples {
        let mut m = Model::new();
        for (&fv, &val) in free_vars.iter().zip(free_vals.iter()) {
            m.set_int(fv, BigInt::from(val));
        }
        let mut m_memo = FxHashMap::default();
        if eval::eval_term(projected, tm, &m, &mut m_memo) != Some(eval::EvalVal::Bool(true)) {
            continue;
        }
        // `ψ(free_vals)` holds: there MUST exist a witness in `witness_range`
        // for `elim_vars` satisfying `formula`.
        let mut found_witness = false;
        let mut witness_tuples: Vec<Vec<i64>> = vec![vec![]];
        for _ in elim_vars {
            let mut next = Vec::new();
            for prefix in &witness_tuples {
                for val in witness_range.clone() {
                    let mut row = prefix.clone();
                    row.push(val);
                    next.push(row);
                }
            }
            witness_tuples = next;
        }
        for wvals in &witness_tuples {
            let mut wm = m.clone();
            for (&ev, &val) in elim_vars.iter().zip(wvals.iter()) {
                wm.set_int(ev, BigInt::from(val));
            }
            let mut w_memo = FxHashMap::default();
            if eval::eval_term(formula, tm, &wm, &mut w_memo) == Some(eval::EvalVal::Bool(true)) {
                found_witness = true;
                break;
            }
        }
        assert!(
            found_witness,
            "soundness violation: projection holds at free={free_vals:?}, but no witness satisfies φ"
        );
    }

    projected
}

#[test]
fn lra_mbp_linear_combination_and_strict_tie_break() {
    use num_rational::Rational64;

    let mut tm = TermManager::new();
    let rs = tm.sorts.real_sort;
    let x = tm.mk_var("x", rs);
    let y = tm.mk_var("y", rs);
    let z = tm.mk_var("z", rs);
    let two = tm.mk_real(Rational64::from_integer(2));
    let three = tm.mk_real(Rational64::from_integer(3));
    let five = tm.mk_real(Rational64::from_integer(5));

    // Bounds on x with a strict/non-strict lower-bound tie at 0:
    // y <= x,  z < x,  x <= y + 2,  2*x + y < 5,  3*x >= y - 5
    // At model: y = 0, z = 0, x = 1/2.
    let b1 = tm.mk_le(y, x);
    let b2 = tm.mk_lt(z, x);
    let y_plus_2 = tm.mk_add([y, two]);
    let b3 = tm.mk_le(x, y_plus_2);
    let two_x = tm.mk_mul([two, x]);
    let two_x_plus_y = tm.mk_add([two_x, y]);
    let b4 = tm.mk_lt(two_x_plus_y, five);
    let three_x = tm.mk_mul([three, x]);
    let y_minus_5 = tm.mk_sub(y, five);
    let b5 = tm.mk_ge(three_x, y_minus_5);
    let formula = tm.mk_and([b1, b2, b3, b4, b5]);

    let mut model = Model::new();
    model.set_real(y, BigRational::from_integer(BigInt::from(0)));
    model.set_real(z, BigRational::from_integer(BigInt::from(0)));
    model.set_real(x, BigRational::new(BigInt::from(1), BigInt::from(2)));

    let x_spur = tm.intern_str("x");
    let result = {
        let mut engine = MbpEngine::new(&mut tm);
        engine
            .project(formula, &[x_spur], &model)
            .expect("LRA projection must succeed")
    };
    assert!(result.is_complete(), "x must be completely eliminated");
    let projected = result.to_formula(&mut tm);

    // No mention of x.
    {
        let engine = MbpEngine::new(&mut tm);
        assert!(!engine.mentions_var(projected, x_spur));
    }

    // Holds in guiding model.
    let mut memo = FxHashMap::default();
    assert_eq!(
        eval::eval_term(projected, &tm, &model, &mut memo),
        Some(eval::EvalVal::Bool(true))
    );

    // Soundness check over a dense rational grid for (y, z): whenever ψ(y, z)
    // holds, the open/closed interval (max(y, z, (y-5)/3), min(y+2, (5-y)/2))
    // must be non-empty (specifically, lower < upper when z is active, so a
    // real witness x always exists).
    for yi in -4..=6 {
        for zi in -4..=6 {
            let yr = BigRational::new(BigInt::from(yi), BigInt::from(2));
            let zr = BigRational::new(BigInt::from(zi), BigInt::from(2));
            let mut m = Model::new();
            m.set_real(y, yr.clone());
            m.set_real(z, zr.clone());
            let mut m_memo = FxHashMap::default();
            if eval::eval_term(projected, &tm, &m, &mut m_memo) != Some(eval::EvalVal::Bool(true)) {
                continue;
            }
            // Lower bounds: y <= x, z < x, (y-5)/3 <= x.
            // Upper bounds: x <= y+2, x < (5-y)/2.
            let lb3 = (&yr - BigRational::from_integer(BigInt::from(5)))
                / BigRational::from_integer(BigInt::from(3));
            let ub1 = &yr + BigRational::from_integer(BigInt::from(2));
            let ub2 = (BigRational::from_integer(BigInt::from(5)) - &yr)
                / BigRational::from_integer(BigInt::from(2));

            let max_lb = [&yr, &zr, &lb3]
                .into_iter()
                .max()
                .expect("non-empty")
                .clone();
            let min_ub = [&ub1, &ub2].into_iter().min().expect("non-empty").clone();
            let lb_strict = zr == max_lb;
            let ub_strict = ub2 == min_ub;
            let witness_exists = if lb_strict || ub_strict {
                max_lb < min_ub
            } else {
                max_lb <= min_ub
            };
            assert!(
                witness_exists,
                "LRA soundness bug at y={yr}, z={zr}: ψ holds but no real x exists"
            );
        }
    }
}

#[test]
fn lia_mbp_cooper_divisibility_non_unit_coefficients() {
    let mut tm = TermManager::new();
    let is = tm.sorts.int_sort;
    let x = tm.mk_var("x", is);
    let y = tm.mk_var("y", is);
    let two = tm.mk_int(2);
    let three = tm.mk_int(3);
    let one = tm.mk_int(1);

    // Tight non-unit integer bounds that REQUIRE divisibility:
    // y <= 2*x  ∧  3*x <= y + 1   (e.g. at y=2, x=1: 2 <= 2 ∧ 3 <= 3;
    // at y=1, 1/2 <= x <= 2/3 has NO integer x!).
    let two_x = tm.mk_mul([two, x]);
    let three_x = tm.mk_mul([three, x]);
    let y_plus_1 = tm.mk_add([y, one]);
    let lb = tm.mk_le(y, two_x);
    let ub = tm.mk_le(three_x, y_plus_1);
    let formula = tm.mk_and([lb, ub]);

    let mut model = Model::new();
    model.set_int(y, BigInt::from(2));
    model.set_int(x, BigInt::from(1));

    assert_lia_mbp_sound(&mut tm, formula, &[x], &[y], &model, -8..=8, -10..=10);
}

#[test]
fn lia_mbp_equality_with_non_unit_coeff_emits_divisibility() {
    let mut tm = TermManager::new();
    let is = tm.sorts.int_sort;
    let x = tm.mk_var("x", is);
    let y = tm.mk_var("y", is);
    let three = tm.mk_int(3);
    let one = tm.mk_int(1);

    // 3*x = y + 1 ∧ x >= 0  at model y = 5, x = 2.
    let three_x = tm.mk_mul([three, x]);
    let y_plus_1 = tm.mk_add([y, one]);
    let eq = tm.mk_eq(three_x, y_plus_1);
    let zero = tm.mk_int(0);
    let ge = tm.mk_ge(x, zero);
    let formula = tm.mk_and([eq, ge]);

    let mut model = Model::new();
    model.set_int(y, BigInt::from(5));
    model.set_int(x, BigInt::from(2));

    assert_lia_mbp_sound(&mut tm, formula, &[x], &[y], &model, -6..=12, -5..=10);
}

#[test]
fn lia_mbp_multi_var_chained_divisibility() {
    let mut tm = TermManager::new();
    let is = tm.sorts.int_sort;
    let x = tm.mk_var("x", is);
    let w = tm.mk_var("w", is);
    let y = tm.mk_var("y", is);
    let two = tm.mk_int(2);
    let three = tm.mk_int(3);

    // Eliminate both x and w:
    // 2*x = w  ∧  3*w = y + x  ∧  w >= 0  (i.e. 5*x = y, x >= 0)
    // At model x = 2, w = 4, y = 10.
    let two_x = tm.mk_mul([two, x]);
    let eq1 = tm.mk_eq(two_x, w);
    let three_w = tm.mk_mul([three, w]);
    let y_plus_x = tm.mk_add([y, x]);
    let eq2 = tm.mk_eq(three_w, y_plus_x);
    let zero = tm.mk_int(0);
    let ge = tm.mk_ge(w, zero);
    let formula = tm.mk_and([eq1, eq2, ge]);

    let mut model = Model::new();
    model.set_int(x, BigInt::from(2));
    model.set_int(w, BigInt::from(4));
    model.set_int(y, BigInt::from(10));

    assert_lia_mbp_sound(&mut tm, formula, &[x, w], &[y], &model, -5..=15, -5..=15);
}

#[test]
fn lia_mbp_mod_and_div_elimination() {
    let mut tm = TermManager::new();
    let is = tm.sorts.int_sort;
    let x = tm.mk_var("x", is);
    let y = tm.mk_var("y", is);
    let two = tm.mk_int(2);
    let one = tm.mk_int(1);

    // (mod x 2) = 1  ∧  y = (div x 2)  ∧  x >= 0
    // At model x = 5, y = 2.
    let x_mod_2 = tm.mk_mod(x, two);
    let eq_mod = tm.mk_eq(x_mod_2, one);
    let x_div_2 = tm.mk_div(x, two);
    let eq_div = tm.mk_eq(y, x_div_2);
    let zero = tm.mk_int(0);
    let ge = tm.mk_ge(x, zero);
    let formula = tm.mk_and([eq_mod, eq_div, ge]);

    let mut model = Model::new();
    model.set_int(x, BigInt::from(5));
    model.set_int(y, BigInt::from(2));

    assert_lia_mbp_sound(&mut tm, formula, &[x], &[y], &model, -4..=6, -10..=15);
}

#[test]
fn mbp_projects_bool_disjunction_and_arith_ite() {
    let mut tm = TermManager::new();
    let is = tm.sorts.int_sort;
    let bs = tm.sorts.bool_sort;
    let x = tm.mk_var("x", is);
    let xp = tm.mk_var("xp", is);
    let b = tm.mk_var("b", bs);
    let one = tm.mk_int(1);
    let five = tm.mk_int(5);

    // (or b (= xp (ite (>= x 5) (+ x 1) x)))  ∧  (not b)  ∧  xp > 5
    // At model: b = false, x = 5, xp = 6.
    // Projecting {b, xp} must yield x >= 5 (and x + 1 > 5, i.e. x >= 5)!
    let ge5 = tm.mk_ge(x, five);
    let x_plus_1 = tm.mk_add([x, one]);
    let ite = tm.mk_ite(ge5, x_plus_1, x);
    let eq_xp = tm.mk_eq(xp, ite);
    let disj = tm.mk_or([b, eq_xp]);
    let not_b = tm.mk_not(b);
    let gt5 = tm.mk_gt(xp, five);
    let formula = tm.mk_and([disj, not_b, gt5]);

    let mut model = Model::new();
    model.set_bool(b, false);
    model.set_int(x, BigInt::from(5));
    model.set_int(xp, BigInt::from(6));

    let b_spur = tm.intern_str("b");
    let xp_spur = tm.intern_str("xp");
    let result = {
        let mut engine = MbpEngine::new(&mut tm);
        engine
            .project(formula, &[b_spur, xp_spur], &model)
            .expect("projection must succeed")
    };
    assert!(result.is_complete(), "both b and xp must be eliminated");
    let projected = result.to_formula(&mut tm);

    // Must hold at x = 5 and fail at x = 4 (where xp = 4 fails xp > 5).
    for (xv, want) in [(4, false), (5, true), (10, true)] {
        let mut m = Model::new();
        m.set_int(x, BigInt::from(xv));
        let mut memo = FxHashMap::default();
        assert_eq!(
            eval::eval_term(projected, &tm, &m, &mut memo),
            Some(eval::EvalVal::Bool(want)),
            "at x={xv}, projected formula must evaluate to {want}"
        );
    }
}
