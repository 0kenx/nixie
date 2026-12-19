//! `tests`: tests for `context`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn each_context_builds_shifts_with_its_own_core_knobs() {
    for wired in [false, true] {
        let mut config = crate::SolverConfig::default();
        config.core_knobs.bv_shift_wiring = wired;
        let mut ctx = Context::with_config(config);
        let sort = ctx.terms.sorts.bitvec(8);
        let x = ctx.declare_const("x", sort);
        let one = ctx.terms.mk_bitvec(1, 8);
        let shifted = ctx.terms.mk_bv_shl(x, one);
        let kind = &ctx.terms.get(shifted).expect("shift term").kind;
        if wired {
            assert!(matches!(kind, TermKind::BvConcat(..)));
        } else {
            assert!(matches!(kind, TermKind::BvShl(..)));
        }
    }
}

// `get_info`'s catch-all arm used to interpolate the (attacker- or
// merely awkward-input-controlled) keyword straight into
// `(error "unsupported info keyword: :{key}")` with no escaping, so a
// `"` in the keyword ended the string literal early and corrupted the
// rest of the SMT-LIB response. It now routes the whole message through
// `format_string_literal`, exactly like every other SMT-LIB string
// value in the workspace.

/// A keyword containing a `"`, a `\`, a `\u`-prefixed literal
/// substring, a non-ASCII code point, and a control character must all
/// come back as a single, well-formed, properly escaped SMT-LIB string
/// literal -- never a bare, unescaped quote that ends the literal
/// early.
#[test]
fn test_get_info_unknown_keyword_with_special_chars_is_escaped() {
    for keyword in [
        "weird\"keyword",
        "weird\\keyword",
        "weird\\u0041keyword",
        "weird\u{e9}keyword",
        "weird\u{0}keyword",
    ] {
        let ctx = Context::new();
        let response = ctx.get_info(keyword);
        assert!(
            response.starts_with("(error "),
            "expected an `(error ...)` response, got {response}"
        );
        // The response must be exactly one well-formed SMT-LIB string
        // literal: scanning past the first `"`, the first *unescaped*
        // `"` reached must be the very last character before the
        // closing `)`.
        let open = response.find('"').expect("response contains a quote");
        let body = &response[open + 1..];
        let mut chars = body.char_indices();
        let mut closed_at = None;
        while let Some((i, c)) = chars.next() {
            if c == '"' {
                // SMT-LIB doubles an embedded quote (`""`); only a
                // *single* trailing quote is the real terminator.
                if body[i + 1..].starts_with('"') {
                    chars.next();
                    continue;
                }
                closed_at = Some(i);
                break;
            }
        }
        let closed_at = closed_at.expect("literal must have an unescaped closing quote");
        assert_eq!(
            &body[closed_at..],
            "\")",
            "the closing quote must be the last thing before `)` in {response}"
        );
    }
}

/// Control: a keyword with no special characters renders exactly as
/// before, with no gratuitous escaping.
#[test]
fn test_get_info_unknown_keyword_plain_ascii_unchanged() {
    let ctx = Context::new();
    assert_eq!(
        ctx.get_info("totally-unknown-keyword"),
        "(error \"unsupported info keyword: :totally-unknown-keyword\")"
    );
}

#[test]
fn test_context_basic() {
    let mut ctx = Context::new();

    let _ = ctx.set_logic("QF_UF");
    assert_eq!(ctx.logic(), Some("QF_UF"));

    let t = ctx.terms.mk_true();
    ctx.assert(t);

    let result = ctx.check_sat();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_context_push_pop() {
    let mut ctx = Context::new();

    let t = ctx.terms.mk_true();
    ctx.assert(t);
    ctx.push();

    let f = ctx.terms.mk_false();
    ctx.assert(f);

    // Should be unsat with false asserted
    let result = ctx.check_sat();
    assert_eq!(result, SolverResult::Unsat);

    ctx.pop();

    // After pop, should be sat again
    let result = ctx.check_sat();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_execute_script() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (check-sat)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output, vec!["sat"]);
}

#[test]
fn test_declare_const() {
    let mut ctx = Context::new();

    let bool_sort = ctx.terms.sorts.bool_sort;
    let int_sort = ctx.terms.sorts.int_sort;

    ctx.declare_const("x", bool_sort);
    ctx.declare_const("y", int_sort);

    let t = ctx.terms.mk_true();
    ctx.assert(t);
    let result = ctx.check_sat();
    assert_eq!(result, SolverResult::Sat);

    // Model should include both constants
    let model = ctx.get_model();
    assert!(model.is_some());
    let model = model.expect("test operation should succeed");
    assert_eq!(model.len(), 2);
}

#[test]
fn test_format_model() {
    let mut ctx = Context::new();

    let bool_sort = ctx.terms.sorts.bool_sort;
    ctx.declare_const("p", bool_sort);

    let t = ctx.terms.mk_true();
    ctx.assert(t);
    let _ = ctx.check_sat();

    let model_str = ctx.format_model();
    assert!(model_str.contains("(model"));
    assert!(model_str.contains("define-fun p () Bool"));
}

#[test]
fn test_get_model_script() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Bool)
            (assert true)
            (check-sat)
            (get-model)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "sat");
    assert!(
        output[1].contains("(model"),
        "Expected '(model' in: {}",
        output[1]
    );
    // Note: Sorts may not always appear in model output if values are default
    // The model format is: (define-fun name () Sort value)
}

#[test]
fn test_push_pop_consts() {
    let mut ctx = Context::new();

    let bool_sort = ctx.terms.sorts.bool_sort;
    ctx.declare_const("a", bool_sort);
    ctx.push();
    ctx.declare_const("b", bool_sort);

    let t = ctx.terms.mk_true();
    ctx.assert(t);
    let _ = ctx.check_sat();

    let model = ctx.get_model().expect("test operation should succeed");
    assert_eq!(model.len(), 2);

    ctx.pop();
    let _ = ctx.check_sat();

    let model = ctx.get_model().expect("test operation should succeed");
    assert_eq!(model.len(), 1);
    assert_eq!(model[0].0, "a");
}

#[test]
fn test_get_assertions() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (assert (not p))
            (get-assertions)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    assert!(output[0].starts_with('('));
    // Should contain both assertions
    assert!(output[0].contains("p"));
}

#[test]
fn test_check_sat_assuming_script() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (check-sat-assuming (q))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    assert_eq!(output[0], "sat");
}

#[cfg(feature = "std")]
#[test]
fn test_get_unsat_assumptions_script() {
    // Regression: `(get-unsat-assumptions)` must be reachable from the
    // SMT-LIB command path (previously the parser rejected it outright).
    // After an `unsat` `check-sat-assuming`, it reports the failed
    // assumptions.
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (check-sat-assuming ((not p)))
            (get-unsat-assumptions)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("script with get-unsat-assumptions should parse and run");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "unsat");
    // The reported set is a non-empty unsatisfiable subset of the
    // assumptions, mentioning the failed literal `p`.
    assert!(output[1].starts_with('('));
    assert!(output[1].contains('p'), "got: {}", output[1]);
    assert_ne!(output[1], "()");
}

#[cfg(feature = "std")]
#[test]
fn test_get_unsat_assumptions_no_assumptions_is_empty() {
    // A plain (unsat) `check-sat` used no assumptions, so
    // `(get-unsat-assumptions)` reports the empty set rather than an error.
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (assert (not p))
            (check-sat)
            (get-unsat-assumptions)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("script should parse and run");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "unsat");
    assert_eq!(output[1], "()");
}

#[test]
fn test_get_option_script() {
    let mut ctx = Context::new();

    let script = r#"
            (set-option :produce-models true)
            (get-option :produce-models)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    assert_eq!(output[0], "true");
}

#[test]
fn test_random_seed_option_is_enforced_and_recorded() {
    // Regression: `:random-seed` used to be a documented no-op ("recorded
    // but not enforced").  It is now threaded into the SAT engine's phase
    // PRNG via Solver::set_random_seed.  The observable contract here is
    // two-fold: (1) `(get-option :random-seed)` reflects exactly the value
    // the user set (recording preserved), and (2) setting a seed keeps the
    // sat/unsat verdict sound – seeding must never change a decidable
    // answer.  A previous silent no-op would still pass (1); the point of
    // this test is that the plumbing is now wired without regressing (2).
    let mut ctx = Context::new();

    ctx.set_option(":random-seed", "42");
    assert_eq!(ctx.get_option("random-seed"), Some("42"));

    // A satisfiable BV problem must still be SAT under a non-default seed.
    let script = r#"
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (bvult x #x0a))
            (check-sat)
        "#;
    let output = ctx
        .execute_script(script)
        .expect("seeded script should parse and run");
    assert_eq!(output, vec!["sat"]);
}

#[test]
fn test_random_seed_zero_and_malformed_are_safe() {
    // Seed `0` is the degenerate xorshift fixed point; the seed-mixing must
    // map it to the historical default rather than freezing the PRNG.  A
    // malformed seed must not corrupt the RNG (it is still recorded so
    // get-option is faithful), and neither must panic.
    let mut ctx = Context::new();

    ctx.set_option(":random-seed", "0");
    assert_eq!(ctx.get_option("random-seed"), Some("0"));

    ctx.set_option(":random-seed", "not-a-number");
    assert_eq!(ctx.get_option("random-seed"), Some("not-a-number"));

    // Solving remains correct after both.
    let script = r#"
            (set-logic QF_LIA)
            (declare-const y Int)
            (assert (> y 5))
            (assert (< y 8))
            (check-sat)
        "#;
    let output = ctx
        .execute_script(script)
        .expect("script should parse and run");
    assert_eq!(output, vec!["sat"]);
}

#[test]
fn reset_allows_a_new_logic_but_reset_assertions_preserves_it() {
    let mut ctx = Context::new();
    ctx.set_logic("QF_UF").unwrap();
    assert!(ctx.set_logic("QF_LIA").is_err());
    ctx.reset_assertions();
    assert!(ctx.set_logic("QF_LIA").is_err());
    ctx.reset();
    ctx.set_logic("QF_LIA").unwrap();
    assert_eq!(ctx.logic(), Some("QF_LIA"));
}

#[test]
fn test_reset_assertions() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (reset-assertions)
            (get-assertions)
            (check-sat)
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "()"); // No assertions after reset
    assert_eq!(output[1], "sat"); // Empty formula is SAT
}

#[test]
fn test_simplify_command() {
    let mut ctx = Context::new();

    let script = r#"
            (simplify (+ 1 2))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    // Should simplify to 3
    assert_eq!(output[0], "3");
}

#[test]
fn test_simplify_complex() {
    let mut ctx = Context::new();

    let script = r#"
            (simplify (* 2 3 4))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    // Should simplify to 24
    assert_eq!(output[0], "24");
}

#[test]
fn test_get_value() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (assert (not q))
            (check-sat)
            (get-value (p q (and p q) (or p q)))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "sat");

    // Parse the get-value output
    let value_output = &output[1];
    assert!(value_output.contains("p"));
    assert!(value_output.contains("q"));
    // p should evaluate to true
    assert!(value_output.contains("true"));
    // q should evaluate to false
    assert!(value_output.contains("false"));
}

#[test]
fn test_get_value_no_model() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (get-value (p))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 1);
    assert!(output[0].contains("error") || output[0].contains("No model"));
}

#[test]
fn test_get_value_after_unsat() {
    let mut ctx = Context::new();

    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (assert p)
            (assert (not p))
            (check-sat)
            (get-value (p))
        "#;

    let output = ctx
        .execute_script(script)
        .expect("test operation should succeed");
    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "unsat");
    assert!(output[1].contains("error") || output[1].contains("No model"));
}

#[test]
fn certified_mode_is_off_by_default() {
    let mut ctx = Context::new();
    assert!(
        !ctx.certified_mode_required,
        "Context::new must not require certified mode"
    );
    assert_eq!(ctx.format_option("certified-mode"), "false");
    assert_eq!(
        ctx.solver_config().certification_mode,
        crate::solver::CertificationMode::Uncertified
    );

    let output = ctx
        .execute_script(
            r#"
                (get-option :certified-mode)
                (declare-const x Int)
                (assert (< x 0))
                (assert (>= x 0))
                (check-sat)
                "#,
        )
        .expect("default theory script should execute");
    assert_eq!(output, vec!["false", "unsat"]);
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_mode_option_checks_boolean_results() {
    let mut ctx = Context::new();
    let output = ctx
        .execute_script(
            r#"
                (set-option :certified-mode true)
                (declare-const p Bool)
                (assert p)
                (assert (not p))
                (check-sat)
                (get-option :certified-mode)
                "#,
        )
        .expect("certified Boolean script should execute");

    assert_eq!(output, vec!["unsat", "true"]);
    assert_eq!(
        ctx.solver_config().certification_mode,
        crate::solver::CertificationMode::Certified
    );
    assert_eq!(ctx.certification_failure(), None);
}

#[test]
fn certified_mode_theory_unsat_fails_closed() {
    // A conflict outside every verifier's fragment fails closed. The example
    // used to be the parity conflict `x = 2y+1 ∧ x = 2z`, integer-infeasible
    // but LP-feasible; since the gate derives Gomory cuts (2026-12 – see
    // `certified_mode_integer_only_unsat_accepts` below) it certifies, and
    // the fail-closed example is now `mod`, which is not a linear atom.
    let mut ctx = Context::new();
    let output = ctx
        .execute_script(
            r#"
                (set-option :certified-mode true)
                (declare-const x Int)
                (assert (= (mod x 2) 1))
                (assert (= (mod x 2) 0))
                (check-sat)
                (get-info :reason-unknown)
                "#,
        )
        .expect("certified theory script should execute");

    assert_eq!(output.len(), 2);
    assert_eq!(output[0], "unknown");
    assert!(
        ctx.certification_failure().is_some(),
        "a refutation through `mod` must be declined, not accepted"
    );
}

#[test]
fn certified_mode_integer_only_unsat_accepts() {
    // The parity conflict is certified through two cuts: the gate's search
    // derives them and the Farkas checker rounds and sums them.
    let mut ctx = Context::new();
    let output = ctx
        .execute_script(
            r#"
                (set-option :certified-mode true)
                (declare-const x Int)
                (declare-const y Int)
                (declare-const z Int)
                (assert (= x (+ (* 2 y) 1)))
                (assert (= x (* 2 z)))
                (check-sat)
                "#,
        )
        .expect("certified theory script should execute");

    assert_eq!(output, vec!["unsat"]);
    assert!(ctx.certification_failure().is_none());
}

#[test]
fn certified_mode_lp_refutable_unsat_accepts() {
    let mut ctx = Context::new();
    let output = ctx
        .execute_script(
            r#"
                (set-option :certified-mode true)
                (declare-const x Int)
                (assert (< x 0))
                (assert (>= x 0))
                (check-sat)
                "#,
        )
        .expect("certified theory script should execute");

    assert_eq!(output.len(), 1);
    assert_eq!(output[0], "unsat");
}

#[test]
fn required_certified_mode_cannot_be_disabled_by_input() {
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let output = ctx
        .execute_script(
            r#"
                (set-option :certified-mode false)
                (reset)
                (get-option :certified-mode)
                (declare-const p Bool)
                (assert p)
                (assert (not p))
                (check-sat)
                "#,
        )
        .expect("required certified script should execute");

    assert_eq!(output, vec!["true", "unsat"]);
    assert_eq!(
        ctx.solver_config().certification_mode,
        crate::solver::CertificationMode::Certified
    );
}

#[test]
fn ordinary_reset_restores_certified_option_default() {
    let mut ctx = Context::new();
    ctx.set_option("certified-mode", "true");
    ctx.reset();

    assert_eq!(ctx.format_option("certified-mode"), "false");
    assert_eq!(
        ctx.solver_config().certification_mode,
        crate::solver::CertificationMode::Uncertified
    );
}

// ======== FSM command surface (agent/memory/guides/fsm-constraints.md) ========

/// A full synthesis script: positive and negative examples over a
/// stay/move automaton, solved through the SMT-LIB command surface,
/// with the found guard assignment validated against the reference
/// interpreter.
#[test]
#[allow(
    clippy::needless_range_loop,
    reason = "the body indexes several parallel slices by the same `i`; an iterator chain would need to `zip` them and still borrow one mutably"
)]
fn fsm_script_synthesis() {
    let mut ctx = Context::new();
    let mut script = String::from("(set-logic ALL)\n");
    script.push_str("(declare-fsm A 3 2)\n");
    script.push_str("(fsm.initial A 0)\n");
    script.push_str("(fsm.accepting A 2)\n");
    for q in 0..3 {
        for s in 0..2 {
            script.push_str(&format!("(declare-const stay{q}_{s} Bool)\n"));
            script.push_str(&format!("(declare-const move{q}_{s} Bool)\n"));
            script.push_str(&format!("(fsm.transition A {q} {q} {s} stay{q}_{s})\n"));
            script.push_str(&format!(
                "(fsm.transition A {q} {} {s} move{q}_{s})\n",
                (q + 1) % 3
            ));
        }
    }
    script.push_str("(fsm.accepts A (0 1 0) pos)\n");
    script.push_str("(fsm.accepts A (1 0) neg)\n");
    script.push_str("(fsm.accepts A () empty)\n");
    script.push_str("(assert pos)\n");
    script.push_str("(assert (not neg))\n");
    script.push_str("(assert (not empty))\n");
    script.push_str("(check-sat)\n");
    script.push_str("(get-value (stay0_0 move0_0))\n");
    let output = ctx.execute_script(&script).expect("script executes");
    assert_eq!(
        output[0], "sat",
        "synthesis must be satisfiable: {output:?}"
    );
    assert!(
        output[1].contains("stay0_0"),
        "get-value answer: {output:?}"
    );
    // Independent validation against the interpreter.
    let model = ctx.solver.model().expect("model after sat");
    let mut twin = nixie_theories::fsm::FsmModel::new(&ctx.terms);
    let a = twin.new_automaton(3, 2).unwrap();
    twin.set_initial(a, 0).unwrap();
    twin.add_accepting(a, 2).unwrap();
    let mut grid = vec![vec![(TermId::new(u32::MAX), TermId::new(u32::MAX)); 2]; 3];
    for q in 0..3 {
        for s in 0..2 {
            let gs = ctx
                .terms
                .mk_var(&format!("stay{q}_{s}"), ctx.terms.sorts.bool_sort);
            let gm = ctx
                .terms
                .mk_var(&format!("move{q}_{s}"), ctx.terms.sorts.bool_sort);
            twin.add_transition(
                a,
                q,
                q,
                nixie_theories::fsm::Label::Symbol(s as u32),
                gs,
                &mut ctx.terms,
            )
            .unwrap();
            twin.add_transition(
                a,
                q,
                (q + 1) % 3,
                nixie_theories::fsm::Label::Symbol(s as u32),
                gm,
                &mut ctx.terms,
            )
            .unwrap();
            grid[q][s] = (gs, gm);
        }
    }
    let true_id = ctx.terms.mk_bool(true);
    let mut value_of_name = std::collections::HashMap::new();
    for q in 0..3 {
        for s in 0..2 {
            let (gs, gm) = grid[q][s];
            value_of_name.insert(
                format!("stay{q}_{s}"),
                *model.assignments().get(&gs).unwrap() == true_id,
            );
            value_of_name.insert(
                format!("move{q}_{s}"),
                *model.assignments().get(&gm).unwrap() == true_id,
            );
        }
    }
    let truth = |t: TermId| -> bool {
        for q in 0..3 {
            for s in 0..2 {
                let (gs, gm) = grid[q][s];
                if t == gs {
                    return value_of_name[&format!("stay{q}_{s}")];
                }
                if t == gm {
                    return value_of_name[&format!("move{q}_{s}")];
                }
            }
        }
        false
    };
    assert!(twin.accepts_under(a, &[0, 1, 0], &truth).unwrap());
    assert!(!twin.accepts_under(a, &[1, 0], &truth).unwrap());
    assert!(!twin.accepts_under(a, &[], &truth).unwrap());
}

/// Epsilon transitions and the empty word through the script surface:
/// an epsilon cycle 0 -> 1 -> 0 accepts "" iff both guards hold.
#[test]
fn fsm_script_epsilon_and_empty_word() {
    let mut ctx = Context::new();
    let script = "(set-logic ALL)\n\
            (declare-fsm A 2 1)\n\
            (fsm.initial A 0)\n\
            (fsm.accepting A 1)\n\
            (declare-const g Bool)\n\
            (declare-const h Bool)\n\
            (fsm.transition A 0 1 eps g)\n\
            (fsm.transition A 1 0 eps h)\n\
            (fsm.accepts A () e0)\n\
            (fsm.accepts A (0) w0)\n\
            (assert e0)\n\
            (assert (not w0))\n\
            (check-sat)\n\
            (push 1)\n\
            (assert (not g))\n\
            (check-sat)\n\
            (pop 1)\n\
            (check-sat)\n";
    let output = ctx.execute_script(script).expect("script executes");
    // sat (g true), then unsat under ¬g, then sat again after pop.
    assert_eq!(output, vec!["sat", "unsat", "sat"]);
}

/// Malformed scripts are command errors: unknown automaton references,
/// duplicate declarations, out-of-range states, non-Boolean guards.
#[test]
fn fsm_script_malformed_inputs_error() {
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(fsm.initial B 0)")
        .expect_err("unknown automaton must error");
    assert!(format!("{err}").contains("unknown automaton"), "{err}");
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(declare-fsm A 2 1)(declare-fsm A 2 1)")
        .expect_err("duplicate declaration must error");
    assert!(format!("{err}").contains("twice"), "{err}");
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(declare-fsm A 2 1)(fsm.initial A 5)")
        .expect_err("out-of-range state must error");
    assert!(format!("{err}").contains("range"), "{err}");
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(declare-fsm A 2 1)(declare-const i Int)(fsm.transition A 0 1 0 i)")
        .expect_err("non-Boolean guard must error");
    assert!(format!("{err}").contains("Boolean"), "{err}");
    let mut ctx = Context::new();
    let err = ctx
        .execute_script("(declare-fsm A 2 1)(fsm.accepts A (9) x)")
        .expect_err("out-of-range word symbol must error");
    assert!(format!("{err}").contains("range"), "{err}");
    let mut ctx = Context::new();
    let err = ctx
        .execute_script(
            "(declare-fsm A 2 1)(fsm.initial A 0)(fsm.accepting A 1)\
                 (declare-const g Bool)(fsm.transition A 0 1 0 g)\
                 (fsm.accepts A (0) r)(fsm.accepts A (0) r)",
        )
        .expect_err("duplicate acceptance name must error");
    assert!(format!("{err}").contains("already used"), "{err}");
}

/// `reset-assertions` keeps the FSM declarations (SMT-LIB: declarations
/// survive) and the model re-registers on the next check.
#[test]
fn fsm_script_reset_assertions_reregisters() {
    let mut ctx = Context::new();
    let script = "(set-logic ALL)\n\
            (declare-fsm A 2 1)\n\
            (fsm.initial A 0)\n\
            (fsm.accepting A 1)\n\
            (declare-const g Bool)\n\
            (fsm.transition A 0 1 0 g)\n\
            (fsm.accepts A (0) w)\n\
            (assert (and w g))\n\
            (check-sat)\n\
            (reset-assertions)\n\
            (assert (not w))\n\
            (check-sat)\n\
            (assert w)\n\
            (check-sat)\n";
    let output = ctx.execute_script(script).expect("script executes");
    // sat; sat (g false); unsat (w and not w – w is still defined by
    // the re-registered constraints, so the contradiction is caught).
    assert_eq!(output, vec!["sat", "sat", "unsat"]);
}

/// `reset` clears FSM declarations entirely.
#[test]
fn fsm_script_reset_clears_declarations() {
    let mut ctx = Context::new();
    let script = "(declare-fsm A 2 1)(reset)(declare-fsm A 2 1)(check-sat)";
    let output = ctx.execute_script(script).expect("script executes");
    assert_eq!(output, vec!["sat"]);
}

/// Guard terms may be full formulas (negations, conjunctions) and are
/// shared across transitions by naming the same term.
#[test]
fn fsm_script_compound_shared_guards() {
    let mut ctx = Context::new();
    let script = "(set-logic ALL)\n\
            (declare-fsm A 2 1)\n\
            (fsm.initial A 0)\n\
            (fsm.accepting A 1)\n\
            (declare-const g Bool)\n\
            (declare-const h Bool)\n\
            (fsm.transition A 0 1 0 (and g h))\n\
            (fsm.transition A 0 1 0 (not g))\n\
            (fsm.accepts A (0) w)\n\
            (push 1)\n\
            (assert (not w))\n\
            (assert (not g))\n\
            (check-sat)\n\
            (pop 1)\n\
            (assert w)\n\
            (assert g)\n\
            (assert h)\n\
            (check-sat)\n";
    let output = ctx.execute_script(script).expect("script executes");
    // With ¬g fixed, the ¬g edge is in: w must be true, so ¬w is unsat.
    // With g and h true, the and-edge is in: w holds, sat.
    assert_eq!(output, vec!["unsat", "sat"]);
}

/// The relevancy arm under its typed knob (`NIXIE_SAT_RELEVANCY=2`: the
/// search leaves a variable with no unsatisfied clause to the model, and the
/// model keeps it unassigned): a function updated under a disjunction, the
/// shape every TLA+ module with a function has, publishes a certified model –
/// the search's decisions were 95% on free strict atoms before it.
#[test]
fn relevancy_without_completion_publishes_the_array_update() {
    let mut ctx = Context::new();
    let mut config = ctx.solver.config().clone();
    config.knobs.sat_relevancy = 2;
    ctx.solver.set_config(config);
    let mut script =
        String::from("(set-logic QF_AUFLIA)\n(declare-fun @base () (Array Int Int))\n");
    for k in 0..=2 {
        script.push_str(&format!("(declare-fun f@{k} () (Array Int Int))\n"));
    }
    let mut init = "@base".to_string();
    for i in 1..=12 {
        init = format!("(store {init} {i} 0)");
    }
    script.push_str(&format!("(assert (= f@0 {init}))\n"));
    for s in 0..2 {
        let disj: Vec<String> = (1..=12)
            .map(|i| format!("(= f@{} (store f@{s} {i} (+ (select f@{s} {i}) 1)))", s + 1))
            .collect();
        script.push_str(&format!("(assert (or {}))\n", disj.join(" ")));
    }
    script.push_str("(check-sat)\n(get-value ((select f@2 7)))\n");
    let out = ctx.execute_script(&script).expect("script executes");
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(
        out[1].starts_with("(((select f@2 7) ") && out[1].ends_with("))"),
        "a published value, got {out:?}"
    );
}

/// A quantified goal runs as before under the knob: the quantifier loops
/// read a total assignment.
#[test]
fn relevancy_leaves_a_quantified_goal_on_the_plain_search() {
    let mut ctx = Context::new();
    let mut config = ctx.solver.config().clone();
    config.knobs.sat_relevancy = 2;
    ctx.solver.set_config(config);
    let script = "(set-logic AUFLIA)
        (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
        (declare-const k Int) (declare-const v Int)
        (assert (= b (store a k v))) (assert (= k 3)) (assert (= v 99))
        (assert (forall ((i Int)) (=> (not (= i k)) (= (select b i) (select a i)))))
        (assert (= (select a 0) 10)) (assert (= (select b 3) 99))
        (check-sat)";
    let out = ctx.execute_script(script).expect("script executes");
    assert_eq!(out, vec!["sat"], "{out:?}");
}

/// Two functions of sets, one cell rewritten each step (a TLA+ record field
/// of sets under `EXCEPT`), six steps: under the relevancy arm the set
/// refinement read every unassigned set equality as denied and minted a
/// witness for it, each round's clauses naming new sets for the next, until
/// the pair budget answered `unknown`; the plain search answers `sat`.
#[test]
fn relevancy_mints_no_set_witness_for_an_unassigned_equality() {
    let mut ctx = Context::new();
    let mut config = ctx.solver.config().clone();
    config.knobs.sat_relevancy = 2;
    ctx.solver.set_config(config);
    let steps = 6;
    let mut script =
        String::from("(set-logic ALL)\n(declare-fun @base () (Array Int (Set Int)))\n");
    for f in 1..=2 {
        for k in 0..=steps {
            script.push_str(&format!(
                "(declare-fun fun{f}@{k} () (Array Int (Set Int)))\n(declare-fun fun{f}@{k}$dom () (Set Int))\n"
            ));
        }
        script.push_str(&format!(
            "(assert (and (= fun{f}@0$dom (set.union (set.singleton 5) (set.singleton 6))) (= fun{f}@0 (store (store @base 5 (as set.empty (Set Int))) 6 (as set.empty (Set Int))))))\n"
        ));
    }
    for k in 0..steps {
        let mut conj = Vec::new();
        for f in 1..=2 {
            conj.push(format!("(= fun{f}@{k}$dom fun{f}@{}$dom)", k + 1));
            conj.push(format!(
                "(= fun{f}@{} (store fun{f}@{k} 5 (set.union (ite (set.member 1 (select fun{f}@{k} 5)) (set.singleton 1) (as set.empty (Set Int))) (set.singleton 1))))",
                k + 1
            ));
        }
        script.push_str(&format!("(assert (and {}))\n", conj.join(" ")));
    }
    script.push_str(&format!(
        "(assert (= (select fun1@{steps} 5) (set.singleton 1)))\n(check-sat)\n"
    ));
    let out = ctx.execute_script(&script).expect("script executes");
    assert_eq!(out, vec!["sat"], "{out:?}");
}

/// A set of datatype pairs the assertions equate with a union of singletons
/// publishes as that union (issue #205): the set model's element values were
/// the built-in tuples over the constructor's components – another sort – so
/// the install refused them as ill-sorted and the printer fell to the empty
/// set, while `(get-value)` answered `true` for a member.
#[test]
fn a_set_of_datatype_pairs_publishes_its_elements() {
    let script = "(set-logic ALL)
        (declare-datatype Pair ((mk (t1 String) (t2 String))))
        (declare-const S (Set Pair))
        (assert (= S (set.union (set.singleton (mk \"a\" \"b\")) (set.singleton (mk \"c\" \"d\")))))
        (check-sat)
        (get-value ((set.member (mk \"a\" \"b\") S)))
        (get-model)";
    let out = Context::new()
        .execute_script(script)
        .expect("script executes");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(
        out[1], "(((set.member (mk \"a\" \"b\") S) true))",
        "{out:?}"
    );
    let model = out[2].replace('\n', " ");
    assert!(
        model.contains("(set.singleton (mk \"a\" \"b\"))")
            && model.contains("(set.singleton (mk \"c\" \"d\"))"),
        "the set prints with its elements, got {model}"
    );
    // And the Int-fielded pairs, closed by an explicit empty set.
    let script = "(set-logic ALL)
        (declare-datatype Pair ((mk (a Int) (b Int))))
        (declare-const S (Set Pair))
        (assert (= S (set.union (set.union (set.singleton (mk 1 2)) (set.singleton (mk 3 4))) (as set.empty (Set Pair)))))
        (check-sat)
        (get-model)";
    let out = Context::new()
        .execute_script(script)
        .expect("script executes");
    assert_eq!(out[0], "sat", "{out:?}");
    let model = out[1].replace('\n', " ");
    assert!(
        model.contains("(mk 1 2)") && model.contains("(mk 3 4)"),
        "got {model}"
    );
}
