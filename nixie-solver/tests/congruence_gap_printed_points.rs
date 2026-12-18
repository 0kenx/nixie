//! The congruence-gap repair sees the model as it will be printed.  Two
//! applications of one function whose arguments take equal values are one
//! point of that function and must read alike; the repair decides an
//! argument pair of the two when their results are known to differ, so that
//! the search either merges the applications or takes the arguments apart.
//!
//! An argument that neither arithmetic nor the model builder values is
//! completed when the model is printed – a free constant from its sort's
//! default, an application from its function's table – so it may land on
//! its counterpart.  Reading "no value" as "not co-located" published a
//! table with one point given two results, and the printed-model check
//! refused it: `unknown` on satisfiable goals, with no deferral in play.
//! Such a pair is co-located unless something values the two apart, and a
//! Boolean result is read as its truth value.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script)
        .expect("script should parse and run")
}

/// QF_UFIDL.  `y = z = 0`, so `g0 (y z)` and `z` take one value without
/// being merged; the candidate held `g0 (x, g0 (y z))` at 1 and `g0 (x z)`
/// at 0, which the third conjunct needs, and the implication needs the
/// first apart from `z`.  Both are the point `(2 0)` of `g0`.
#[test]
fn two_applications_at_one_printed_point_are_made_to_agree() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (declare-fun g0 (Int Int) Int)
        (declare-fun p (Int) Bool)
        (assert (and (or (= 5 3) (p 10))
                     (=> (= (g0 x (g0 y z)) z) (>= -1 (g0 (- z z) z)))
                     (= (- z (g0 x z)) (- y (g0 z y)))))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// QF_UFLIA.  The two `p` applications sit at arguments nothing values, and
/// the goal commits them to opposite truth values: their arguments have to
/// be decided, or the printed completion gives both the value `0`.  Pins the
/// Boolean reading: with results read as numbers only, this very goal was
/// the first build's regression (`unknown`, where `main` says `sat`).
#[test]
fn two_boolean_applications_committed_apart_are_decided() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (declare-fun f0 (Int) Int)
        (declare-fun g0 (Int Int) Int)
        (declare-fun p (Int) Bool)
        (assert (and (not (p (g0 z (ite (p y) z x))))
                     (p (g0 z (g0 y y)))
                     (= (g0 (g0 z z) (g0 z x)) y)
                     (and (= 0 (f0 10)) (= 1 (g0 (f0 z) y)))))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}
