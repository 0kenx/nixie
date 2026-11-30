//! Regression tests for theory-combination gaps found while preparing the
//! strict clauses of issue #71 (the shorter search they take reaches these
//! candidates more often; each reproduces on its own):

//! * a function application minted by a quantifier instantiation takes its
//!   numeral arguments unpinned, so the combination never paired `(y, 4)`
//!   and the congruence `f(y) = f(4)` never fired (a non-functional
//!   candidate, `unknown` for a `sat` goal);
//!
//! Each test drives the whole solver as an SMT-LIB2 client would.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script)
        .expect("script should parse and run")
}

/// Arithmetic entails `y = 4`, MBQI instantiates the pattern at `4`, and the
/// search takes the `>` branch of `f(y) > f(3)`: the candidate gives
/// `(f 4)` its default while `f(y) > f(3) = 0` forces `f(y) = 1`.  The
/// instance's `4` is pinned like an asserted constant argument, the
/// combination's model-equal probe pairs it with `y`, the entailed equality
/// merges the two in the congruence closure, and the model is a function.
/// Before the pin: `unknown` ("unverified function interpretation").
#[test]
fn an_instance_constant_argument_is_pinned_into_the_combination() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (forall ((z Int)) (>= (f z) 0)))
        (assert (= x 2))
        (assert (= y (+ x 2)))
        (assert (> (f y) (f 3)))
        (check-sat)
        (get-value ((f 4) (f y) y))
    "#);
    assert_eq!(output[0], "sat", "a satisfiable UFLIA goal must not be refused");
    let values = output[1].replace(' ', "");
    assert!(
        values.contains("((f4)1)") && values.contains("((fy)1)") && values.contains("(y4)"),
        "f must be a function at the point the instance created: {values}"
    );
}

