//! Regression tests for theory-combination gaps found while preparing the
//! strict clauses of issue #71 (the shorter search they take reaches these
//! candidates more often; each reproduces on its own):

//! * a function application minted by a quantifier instantiation takes its
//!   numeral arguments unpinned, so the combination never paired `(y, 4)`
//!   and the congruence `f(y) = f(4)` never fired (a non-functional
//!   candidate, `unknown` for a `sat` goal);
//! * the pattern term of a quantifier (`(g x)` under `forall x. …`) was read
//!   as a point of the ground problem by the function-consistency check;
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

/// The pattern term `(g x)` of a quantifier is no point of the ground
/// problem: the candidate carries the value the nested check last read at
/// the bound variable, and pairing it with `(g 0.0)` reported a collision
/// no instance of the quantifier is (`unknown` for a `sat` goal).
#[test]
fn a_quantifier_pattern_term_is_no_collision_point() {
    let output = run(r#"
        (set-logic UFLRA)
        (declare-fun f (Real) Real)
        (declare-fun g (Real) Real)
        (assert (forall ((x Real))
          (=> (>= x 0.0) (>= (f x) 0.0))))
        (assert (forall ((x Real))
          (=> (and (>= x 0.0) (<= x 10.0))
              (<= (f x) (g x)))))
        (assert (forall ((x Real))
          (=> (and (>= x 0.0) (<= x 10.0))
              (= (g x) (+ (* 2.0 x) 1.0)))))
        (assert (= (f 0.0) 0.5))
        (assert (= (f 5.0) 8.0))
        (assert (= (g 0.0) 1.0))
        (assert (= (g 5.0) 11.0))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

