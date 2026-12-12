//! End-to-end solver regression tests for chained `let` conjunctions and
//! disjunctions:
//! - a deep chained `let` conjunction with an `ite` leaf stays linear through
//!   `assert_fold` / `ctx_simplify`, `purify_arith`, `Simplifier` and model
//!   evaluation/certification (both `sat` and `unsat`);
//! - a deep negated `let` disjunction under `QF_NIA` survives `purify_arith`
//!   and `Simplifier` on a constrained 1 MiB stack without stack overflow.

use nixie_solver::Context;

fn chained_let_and_script(n: usize, logic: &str, with_ite: bool, unsat: bool) -> String {
    let mut s = format!("(set-logic {logic})\n");
    for i in 0..n {
        s.push_str(&format!(
            "(declare-fun b{i} () Bool)(declare-fun c{i} () Bool)(declare-fun v{i} () Int)\n"
        ));
    }
    s.push_str("(assert\n");
    for i in 0..n {
        let prev = if i == 0 {
            if with_ite {
                "(= v0 (ite b0 1 0))".to_string()
            } else {
                "true".to_string()
            }
        } else {
            format!("$x{}", i - 1)
        };
        let step = if i == 0 {
            "(= v0 1)".to_string()
        } else {
            format!("(= v{i} (+ v{} 1))", i - 1)
        };
        s.push_str(&format!(
            " (let (($x{i} (and (and (= b{i} c{i}) {step}) {prev})))\n"
        ));
    }
    if unsat {
        s.push_str(&format!(" (and $x{} (not (= b0 c0)))", n - 1));
    } else {
        s.push_str(&format!(" $x{}", n - 1));
    }
    for _ in 0..n {
        s.push(')');
    }
    s.push_str(")\n(check-sat)\n");
    s
}

#[test]
fn chained_let_conjunction_with_ite_solves_sat_and_unsat_cleanly() {
    for (unsat, expected) in [(false, "sat"), (true, "unsat")] {
        let script = chained_let_and_script(200, "QF_LIA", true, unsat);
        let mut ctx = Context::new();
        let output = ctx
            .execute_script(&script)
            .expect("chained let conjunction script must execute");
        assert_eq!(output, vec![expected.to_string()], "unsat={unsat}");
    }
}

#[test]
fn wide_chained_let_conjunction_with_ite_asserts_linearly() {
    // Mirrors the `array_1-1-O0` shape: thousands of chained `let` bindings
    // with an `ite` leaf that activates `assert_fold` / `ctx_simplify`.
    let script = chained_let_and_script(5_000, "QF_LIA", true, false).replace("(check-sat)\n", "");
    let mut ctx = Context::new();
    let output = ctx
        .execute_script(&script)
        .expect("wide chained let conjunction with ite must assert cleanly");
    assert!(output.is_empty());
}

#[test]
fn chained_let_conjunction_certifies_sat_over_unflattened_certificate_root() {
    // Certified mode checks `certificate_assertions` (the caller's original
    // unflattened `And` chain of depth > ENCODE_DEPTH_LIMIT) directly.
    let mut script = String::from("(set-option :certified-mode true)\n(set-logic QF_LIA)\n");
    let n = 1_500usize;
    for i in 0..n {
        script.push_str(&format!("(declare-fun p{i} () Bool)\n"));
    }
    script.push_str("(assert\n");
    for i in 0..n {
        let prev = if i == 0 {
            "true".to_string()
        } else {
            format!("$x{}", i - 1)
        };
        script.push_str(&format!(" (let (($x{i} (and p{i} {prev})))\n"));
    }
    script.push_str(&format!(" $x{}", n - 1));
    for _ in 0..n {
        script.push(')');
    }
    script.push_str(")\n(check-sat)\n");

    let mut ctx = Context::new();
    let output = ctx
        .execute_script(&script)
        .expect("certified chained let conjunction must execute");
    assert_eq!(output, vec!["sat".to_string()]);
}

#[test]
fn deep_negated_let_disjunction_survives_qf_nia_purify_on_one_mib_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let n = 5_000usize;
            let mut script = String::from("(set-logic QF_NIA)\n");
            for i in 0..n {
                script.push_str(&format!("(declare-fun p{i} () Bool)\n"));
            }
            script.push_str("(assert (not\n");
            for i in 0..n {
                let prev = if i == 0 {
                    "false".to_string()
                } else {
                    format!("$y{}", i - 1)
                };
                script.push_str(&format!(" (let (($y{i} (or p{i} {prev})))\n"));
            }
            script.push_str(&format!(" $y{}", n - 1));
            for _ in 0..n {
                script.push(')');
            }
            script.push_str("))\n(check-sat)\n");

            let mut ctx = Context::new();
            let output = ctx
                .execute_script(&script)
                .expect("negated chained let disjunction must execute");
            assert_eq!(output, vec!["sat".to_string()]);
        })
        .expect("spawning 1 MiB stack thread must succeed");

    handle
        .join()
        .expect("deep negated disjunction must not overflow a 1 MiB stack");
}
