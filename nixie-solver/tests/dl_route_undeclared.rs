//! An input that declares no logic takes the pure difference-logic route on
//! the structure alone (issues #157, #201).
//!
//! The route – the dense integer core as the only arithmetic engine – was
//! gated on a declared `QF_IDL`. An API-level caller declares nothing: a
//! model checker asserting its own encoding, and every query it makes goes
//! down the general path, which is very poor on exactly this vocabulary. A
//! path of sixteen counters over forty steps, a plain conjunction of
//! difference equalities, took the general path 3.0 s and 889 conflicts to
//! find a model – one conflict per stray polarity of a trichotomy's strict
//! atom, each found only at the final check – against 44 ms and none on the
//! route; disjunctive, 44 s against 1.1 s; forty incremental steps of it,
//! 186 s against 0.44 s.
//!
//! With no logic to promise the vocabulary, the structure must say it:
//! every arithmetic atom a difference, integers only, no function
//! application, no `ite` result, no quantifier – and **Booleans and integers
//! alone** (`StaticFeatures::only_booleans_and_integers`). The last is what a
//! declared `QF_IDL` can express and no more: the closure is not combined
//! with another theory.

use nixie_solver::{Context, SolverResult};

/// One path of `n` counters over `steps` steps, a step incrementing one of
/// them and leaving the others: a conjunction of difference equalities.
fn counters_path(n: usize, steps: usize) -> String {
    let mut s = String::new();
    for step in 0..=steps {
        for i in 0..n {
            s.push_str(&format!("(declare-fun x{i}@{step} () Int)\n"));
        }
    }
    let init: Vec<String> = (0..n).map(|i| format!("(= x{i}@0 0)")).collect();
    s.push_str(&format!("(assert (and {}))\n", init.join(" ")));
    for step in 0..steps {
        let conj: Vec<String> = (0..n)
            .map(|j| {
                if j == step % n {
                    format!("(= x{j}@{} (+ x{j}@{step} 1))", step + 1)
                } else {
                    format!("(= x{j}@{} x{j}@{step})", step + 1)
                }
            })
            .collect();
        s.push_str(&format!("(assert (and {}))\n", conj.join(" ")));
    }
    s.push_str("(check-sat)\n(get-model)\n");
    s
}

fn run(script: &str) -> (Vec<String>, String) {
    let mut ctx = Context::new();
    let out = ctx.execute_script(script).expect("executes");
    (out, ctx.get_statistics())
}

fn verdict(out: &[String]) -> SolverResult {
    match out
        .iter()
        .map(String::as_str)
        .find(|l| l.starts_with("unsat") || l.starts_with("sat") || l.starts_with("unknown"))
    {
        Some("unsat") => SolverResult::Unsat,
        Some("sat") => SolverResult::Sat,
        _ => SolverResult::Unknown,
    }
}

fn conflicts(stats: &str) -> u64 {
    let after = &stats[stats.find(":conflicts ").expect("a conflicts count") + 11..];
    after
        .split_whitespace()
        .next()
        .and_then(|n| n.parse().ok())
        .expect("a number")
}

/// A satisfiable conjunction of differences is propagated to a model, not
/// refuted into one: no conflict, declared or not.
#[test]
fn a_conjunction_of_differences_takes_the_route_without_a_declared_logic() {
    for logic in ["", "(set-logic QF_IDL)\n"] {
        let script = format!("{logic}{}", counters_path(4, 10));
        let (out, stats) = run(&script);
        assert_eq!(verdict(&out), SolverResult::Sat, "{logic}");
        assert!(
            conflicts(&stats) == 0,
            "{logic}: the general path refutes a complete assignment first: {stats}"
        );
        // And the model is one: the first step increments `x0`.
        assert!(
            out.join("\n").contains("(define-fun x0@1 () Int 1)"),
            "{logic}: {out:?}"
        );
    }
}

/// An array beside the integers is not Booleans and integers alone: the
/// general path, which combines them.
#[test]
fn an_array_beside_the_integers_keeps_the_general_path() {
    let script = "
(declare-fun a () (Array Int Int))
(declare-fun x () Int)
(declare-fun y () Int)
(assert (= x 1))
(assert (= y 1))
(assert (distinct (select a x) (select a y)))
(check-sat)
";
    let (out, _) = run(script);
    assert_eq!(verdict(&out), SolverResult::Unsat, "{out:?}");
}

/// Nor is a function application, and a string beside the integers still is:
/// a string variable is a constant by another name.
#[test]
fn a_function_keeps_the_general_path_and_a_string_does_not() {
    let uf = "
(declare-fun f (Int) Int)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (= x 1))
(assert (= y 1))
(assert (distinct (f x) (f y)))
(check-sat)
";
    let (out, _) = run(uf);
    assert_eq!(verdict(&out), SolverResult::Unsat, "{out:?}");
    let strings = "
(declare-fun pc () String)
(declare-fun x () Int)
(assert (= pc \"ready\"))
(assert (< x 3))
(check-sat)
(get-model)
";
    let (out, _) = run(strings);
    assert_eq!(verdict(&out), SolverResult::Sat, "{out:?}");
    assert!(out.join("\n").contains("\"ready\""), "{out:?}");
}
