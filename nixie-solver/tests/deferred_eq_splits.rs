//! The deferred strict split of a numeric equality with a passive side
//! (issue #145, first slice).  In QF_UFIDL, and in QF_UFLIA under
//! `NIXIE_EQ_DEFER_SPLIT_UFLIA`, an equality whose side is a variable or an
//! application under no arithmetic operator, no `ite` and no function
//! argument, takes no trichotomy when asserted: the arithmetic is free to
//! give the two sides one value until a final check finds the disequality
//! asserted with the sides co-located – then the trichotomy is emitted and
//! the search orders the pair – or until a candidate model violates the
//! disequality, which the refutation gate catches.
//!
//! What pins the mechanism: the satisfiable split test last in the file
//! answers `unknown` with both demand paths removed, and `sat` while either
//! stands – the two are redundant on it.  The unsatisfiable cases are
//! refuted through the gate's other paths as well, with or without a
//! demand; they pin the answer, not the path.
//!
//! QF_UFLIA defers only under its knob (the first slice's whole-logic
//! measurement lost 58 satisfiable Wisa goals there), so the goals under it
//! run on a context that turns the knob on; the rest on the default one.

use nixie_solver::{Context, SolverConfig};

/// `script`'s output lines on the default context: QF_UFIDL defers.
fn run(script: &str) -> Vec<String> {
    run_with(Context::new(), script)
}

/// The same under a logic that defers: QF_UFIDL on the default context,
/// QF_UFLIA with its knob on.
fn run_deferring(logic: &str, script: &str) -> Vec<String> {
    let context = if logic == "QF_UFLIA" {
        Context::with_config(SolverConfig {
            knobs: nixie_solver::SolverKnobs {
                eq_defer_split_uflia: true,
                ..Default::default()
            },
            ..SolverConfig::default()
        })
    } else {
        Context::new()
    };
    run_with(context, script)
}

fn run_with(mut context: Context, script: &str) -> Vec<String> {
    context
        .execute_script(script)
        .expect("script should parse and run")
}

/// Two passive integers pinned to one value against an asserted disequality:
/// arithmetic refutes each strict branch, so the refutation needs the split.
#[test]
fn a_pinned_collision_of_a_deferred_pair_is_refuted() {
    for logic in ["QF_UFLIA", "QF_UFIDL"] {
        let output = run_deferring(
            logic,
            &format!(
                r#"
            (set-logic {logic})
            (declare-const x Int)
            (declare-const y Int)
            (assert (not (= x y)))
            (assert (= x 0))
            (assert (= y 0))
            (check-sat)
        "#
            ),
        );
        assert_eq!(output, vec!["unsat"], "{logic}");
    }
}

/// The satisfiable control: the split is proposed, one branch is taken, and
/// the model separates the pair (the model-refutation gate would otherwise
/// reject a candidate that printed them equal).
#[test]
fn a_disequality_of_two_free_integers_gets_a_model_that_separates_them() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (assert (distinct x y z))
        (check-sat)
        (get-value (x y z))
    "#);
    assert_eq!(output[0], "sat");
    let values: Vec<i64> = output[1]
        .chars()
        .filter(|c| c.is_ascii_digit() || *c == '-' || *c == ' ')
        .collect::<String>()
        .split_whitespace()
        .filter_map(|t| t.parse().ok())
        .collect();
    assert_eq!(values.len(), 3, "three values in {}", output[1]);
    assert_ne!(values[0], values[1]);
    assert_ne!(values[0], values[2]);
    assert_ne!(values[1], values[2]);
}

/// A disequality the assignment does not force is left alone: `(or p (not (= x y)))`
/// with `p` true asks nothing of `x` and `y`, and the model may collide them.
#[test]
fn a_disequality_in_a_disjunction_nobody_takes_is_not_split() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const p Bool)
        (assert (or p (not (= x y))))
        (assert p)
        (assert (= x 0))
        (assert (= y 0))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// Through a function: `f(x) = f(y) = 3` with `x ≠ y` is satisfiable (the
/// function need not be injective), and the model keeps `x` and `y` apart.
#[test]
fn a_disequality_under_a_function_stays_satisfiable_with_distinct_arguments() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= (f x) 3))
        (assert (= (f y) 3))
        (assert (not (= x y)))
        (check-sat)
        (get-value (x y))
    "#);
    assert_eq!(output[0], "sat");
    let values: Vec<i64> = output[1]
        .chars()
        .filter(|c| c.is_ascii_digit() || *c == '-' || *c == ' ')
        .collect::<String>()
        .split_whitespace()
        .filter_map(|t| t.parse().ok())
        .collect();
    assert_eq!(values.len(), 2, "two values in {}", output[1]);
    assert_ne!(values[0], values[1], "x and y differ");
}

/// The arithmetic itself pins a deferred pair equal: `x − y = 0` with
/// `x ≠ y` asserted.  The combination merges the entailed equality in EUF
/// and conflicts with the disequality, or the split makes arithmetic refute
/// both branches; either way the goal is refuted, never `unknown`.
#[test]
fn an_entailed_equality_against_a_deferred_disequality_is_refuted() {
    for logic in ["QF_UFLIA", "QF_UFIDL"] {
        let output = run_deferring(
            logic,
            &format!(
                r#"
            (set-logic {logic})
            (declare-const x Int)
            (declare-const y Int)
            (declare-const d Int)
            (assert (= d (- x y)))
            (assert (= d 0))
            (assert (not (= x y)))
            (check-sat)
        "#
            ),
        );
        assert_eq!(output, vec!["unsat"], "{logic}");
    }
}

/// The deferral is per scope: a popped disequality leaves no trace, and the
/// same pair asserted equal in the next scope is accepted.
#[test]
fn a_popped_disequality_leaves_no_deferred_split_behind() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-const x Int)
        (declare-const y Int)
        (push)
        (assert (not (= x y)))
        (check-sat)
        (pop)
        (assert (= x y))
        (check-sat)
        (push)
        (assert (= x 0))
        (assert (= y 1))
        (check-sat)
        (pop)
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat", "sat", "unsat", "sat"]);
}

/// Under another logic the rule does not run: QF_LIA keeps every trichotomy,
/// and a pinned collision is refuted the way it always was.
#[test]
fn another_logic_keeps_its_trichotomies() {
    let output = run(r#"
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (assert (not (= x y)))
        (assert (= x 0))
        (assert (= y 0))
        (check-sat)
    "#);
    assert_eq!(output, vec!["unsat"]);
}

/// The split itself.  `a` and `b` are passive (tied by an equality to `u`
/// and `v`, never under an operator), so `(distinct a b)` is deferred.  With
/// `u ≤ 0` and `v ≥ 0` the arithmetic's first model puts `u` and `v` both at
/// `0`, so `a = b`: the final check co-locates the pair, the split is
/// emitted, and the search takes a branch that separates them (`a = −1`,
/// `b = 0`).  Without the split the one complete assignment is blocked as a
/// model and the goal degrades to `unknown`: a satisfiable goal lost.
#[test]
fn a_collision_the_bounds_leave_room_to_fix_takes_its_split_and_stays_sat() {
    for logic in ["QF_UFLIA", "QF_UFIDL"] {
        let output = run_deferring(
            logic,
            &format!(
                r#"
            (set-logic {logic})
            (declare-const a Int)
            (declare-const b Int)
            (declare-const u Int)
            (declare-const v Int)
            (assert (= a u))
            (assert (= b v))
            (assert (<= u 0))
            (assert (>= v 0))
            (assert (distinct a b))
            (check-sat)
        "#
            ),
        );
        assert_eq!(output, vec!["sat"], "{logic}");
    }
}
