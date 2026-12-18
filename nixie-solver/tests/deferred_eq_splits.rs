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
//!
//! Two of the losses had a cause of their own, and the last four tests pin
//! the repairs.  A committed disequality on a deferred pair that arithmetic
//! holds no value for was never demanded: the model builder completed the
//! free side with a default the function certificate refuses.  And the
//! congruence-gap repair saw no gap between two applications whose arguments
//! it could not value – an argument that is itself an application, or one
//! the closure already merged – nor between applications arithmetic does
//! not value; that hole is `main`'s own, with no deferral in play.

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

/// A committed disequality between two applications arithmetic never valued
/// (QF_UFIDL, the default configuration).  Each application's only constraint
/// is this disequality, so neither has a tableau column: the final check
/// must demand the split rather than read "no value" as "apart", or the
/// builder's default `0` for both is what the certificate sees.
#[test]
fn a_disequality_of_two_unvalued_applications_is_witnessed_by_arithmetic() {
    let output = run(r#"
        (set-logic QF_UFIDL)
        (declare-const x Int)
        (declare-const y Int)
        (declare-fun f0 (Int) Int)
        (declare-fun f1 (Int) Int)
        (declare-fun p (Int) Bool)
        (assert (and (p (f1 (ite (not (= x x)) y y)))
                     (p y)
                     (or (ite (not (= (f1 (f1 x)) (f1 y)))
                              (not (= y y))
                              (>= (f1 y) (f0 (- y x))))
                         (not (p (f1 (f0 x)))))))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// A congruence gap behind application-valued arguments, with no deferral
/// in play (QF_UFLIA, the default configuration).  `g0 (g0 y x) …` and
/// `g0 (g0 x x) …` co-locate whenever the inner applications read alike; the
/// repair used to compare those arguments by a term walk that values no
/// application, dismissed the pair, and the candidate's function table
/// read one point of `g0` two ways: `unknown` on a satisfiable goal.
#[test]
fn a_congruence_gap_behind_application_valued_arguments_is_repaired() {
    let output = run(r#"
        (set-logic QF_UFLIA)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (declare-fun g0 (Int Int) Int)
        (declare-fun p (Int) Bool)
        (assert (and (or (> 0 (g0 (g0 y x) (+ z x)))
                         (distinct (g0 (g0 x x) (+ x y)) 0))
                     (> (g0 (g0 y y) (g0 x y)) y)))
        (check-sat)
    "#);
    assert_eq!(output, vec!["sat"]);
}

/// The gap next to a merged argument, under the QF_UFLIA knob.  With `x = f0 x`
/// committed the applications `g0 1 (f0 x)` and `g0 x x` take equal-valued
/// arguments while the goal forces their results apart; the first one sits
/// only under `distinct`, so arithmetic has no value for it.  The first
/// slice's build published a model whose `g0` table gave that one point two
/// results, and the printed-model check refused it.
#[test]
fn a_free_application_beside_its_argument_equal_twin_keeps_the_goal_sat() {
    let output = run_deferring(
        "QF_UFLIA",
        r#"
        (set-logic QF_UFLIA)
        (declare-const x Int)
        (declare-fun f0 (Int) Int)
        (declare-fun f1 (Int) Int)
        (declare-fun g0 (Int Int) Int)
        (declare-fun p (Int) Bool)
        (assert (and (distinct 0 (+ (ite (= x x) x x) x) (f1 (f1 x)))
                     (and (distinct (+ (f1 x) x) (f0 x) (g0 1 (f0 x)))
                          (and (= (f0 (f0 x))
                                  (ite (not (= x (f0 x)))
                                       (ite (distinct x x x) x x)
                                       (g0 x x)))
                               (= (+ (f0 x) 1) (f1 x))))
                     (distinct (ite (> x (f1 x)) -1 (f1 x))
                               x
                               (g0 (+ x x) (g0 x x)))))
        (check-sat)
    "#,
    );
    assert_eq!(output, vec!["sat"]);
}

/// A Wisa goal under the QF_UFLIA knob: the first slice's build answered
/// `unknown` here in 951 conflicts, its candidate carrying a `select_format`
/// application the builder had completed with a default.
#[test]
fn a_wisa_goal_keeps_its_answer_under_the_qf_uflia_knob() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/wisa_xs-08-06-4-5-4-1.smt2"
    );
    let script = std::fs::read_to_string(path).expect("fixture wisa_xs-08-06-4-5-4-1.smt2");
    let output = run_deferring("QF_UFLIA", &script);
    assert_eq!(output, vec!["sat"]);
}
