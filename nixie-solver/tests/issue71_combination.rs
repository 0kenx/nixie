//! Regression tests for the theory-combination gaps the strict clauses of
//! issue #71 exposed.  The clauses let unit propagation fix the strict atoms
//! of an equality, so the search reaches a candidate with fewer decisions –
//! and three things that the longer search had been papering over showed:
//!
//! * a function application minted by a quantifier instantiation takes its
//!   numeral arguments unpinned, so the combination never paired `(y, 4)`
//!   and the congruence `f(y) = f(4)` never fired (a non-functional
//!   candidate, `unknown` for a `sat` goal);
//! * the pattern term of a quantifier (`(g x)` under `forall x. …`) was read
//!   as a point of the ground problem by the function-consistency check;
//! * the set-model synthesis re-minted a witness whose default value already
//!   agreed with every element it collided with, and the members spelled
//!   through its selectors read as fresh elements that exceeded a
//!   cardinality target.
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
///
/// The relevant set has since stopped minting that `(f 4)` on a goal like
/// this one – a constant argument of an application contributes the constant,
/// so the instance is `(>= (f y) 0)` – and the paths that still arrive with
/// a numeral (a finite-range expansion's `(f 0)`, `(f 1)`, a bounded box's
/// points) are what the pin carries: `finite_range_expansion`, the
/// bounded-box injectivity of `mbqi_sat_certification` and the kept
/// instantiation of `scope_rebase_adversarial`.  This goal keeps its verdict
/// and its function at the point.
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
    assert_eq!(
        output[0], "sat",
        "a satisfiable UFLIA goal must not be refused"
    );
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

/// A join whose middle the cardinality of its operand fixes: `(1, 3) ∈
/// r ⋈ s` with `|s| = 1` and `(5, 3) ∈ s` forces the witness `5`, so the
/// model is `r ∋ (1, 2), (1, 5)` and `s = {(5, 3)}`.  The synthesis used to
/// re-mint the extensionality witness of `r ≠ s` to a fresh tuple whose
/// second component turned the selector-spelled member `(5, sel₂ k) ∈ s`
/// into a second element of `s`, and declined the whole sort (`unknown`).
#[test]
fn a_join_over_a_singleton_operand_keeps_its_witness() {
    let output = run(r#"
        (set-logic ALL)
        (declare-const r (Relation Int Int))
        (declare-const s (Relation Int Int))
        (assert (set.member (tuple 1 2) r))
        (assert (set.member (tuple 5 3) s))
        (assert (= (set.card s) 1))
        (assert (set.member (tuple 1 3) (rel.join r s)))
        (check-sat)
        (get-value ((set.member (tuple 1 5) r) (set.card s)))
    "#);
    assert_eq!(
        output[0], "sat",
        "a satisfiable relation-join goal must not be refused"
    );
    let values = output[1].replace(' ', "");
    assert!(
        values.contains("true") && values.contains("1"),
        "the join's middle is 5 and s is a singleton: {values}"
    );
}
