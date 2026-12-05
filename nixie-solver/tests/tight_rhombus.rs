//! End-to-end pins for the LIA two-row combination pass (issue #140): the
//! tight rhombus is refuted at every size, its boundary variants stay
//! satisfiable, the refutation needs integer variables, and it lives and
//! dies with the assertions it cites.

use nixie_solver::Context;

/// Run a script and return every `sat` / `unsat` / `unknown` line, in order.
fn verdicts(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script(script)
        .expect("script should parse and run");
    out.into_iter()
        .filter(|line| matches!(line.as_str(), "sat" | "unsat" | "unknown"))
        .collect()
}

/// The SMT-LIB shape: `a`, `b` the coefficients, the boxes `[0, w−1]` and
/// `[1, w]` on `a·x − (b+1)·y` and `(a+1)·x − b·y`.
fn rhombus(a: u128, b: u128, w: u128, sort: &str) -> String {
    format!(
        "(declare-fun x () {sort})\n(declare-fun y () {sort})\n\
         (assert (<= 0 (- (* {a} x) (* {} y))))\n\
         (assert (<= (- (* {a} x) (* {} y)) {}))\n\
         (assert (<= 1 (- (* {} x) (* {b} y))))\n\
         (assert (<= (- (* {} x) (* {b} y)) {w}))\n",
        b + 1,
        b + 1,
        w - 1,
        a + 1,
        a + 1
    )
}

/// The 22 SMT-LIB files: coefficients 273·s and 283·s against 245·s, with
/// `s = 10^(size+1)`, boxes of width `s`.
#[test]
fn the_tight_rhombus_is_refuted_at_every_size() {
    for (p, q) in [(273u128, 245u128), (283, 245)] {
        for size in 0..=10u32 {
            let s = 10u128.pow(size + 1);
            let script = format!(
                "(set-logic QF_LIA)\n{}(check-sat)\n",
                rhombus(p * s, q * s, s, "Int")
            );
            assert_eq!(verdicts(&script), ["unsat"], "{p}-{q} size {size}");
        }
    }
}

/// A box wide enough to hold a multiple of the factor has an integer point:
/// the pass claims nothing and the solver finds it.
#[test]
fn a_rhombus_with_room_for_a_lattice_point_is_satisfiable() {
    let s = 10_000u128;
    let script = format!(
        "(set-logic QF_LIA)\n{}(check-sat)\n(get-value (x y))\n",
        rhombus(273 * s, 245 * s, 100 * s, "Int")
    );
    assert_eq!(verdicts(&script), ["sat"]);
}

/// Over the reals the rhombus has a point: the combination's integer
/// rounding is sound only on integer variables.
#[test]
fn over_the_reals_the_rhombus_is_satisfiable() {
    let s = 10_000_000u128;
    let script = format!(
        "(set-logic QF_LRA)\n{}(check-sat)\n",
        rhombus(273 * s, 245 * s, s, "Real")
    );
    assert_eq!(verdicts(&script), ["sat"]);
}

/// The refutation lives and dies with its assertions: the second row's
/// bounds inside a scope refute there, and the popped script is
/// satisfiable again.
#[test]
fn popping_one_rows_bounds_withdraws_the_refutation() {
    let s = 10_000_000u128;
    let script = format!(
        "(set-logic QF_LIA)\n\
         (declare-fun x () Int)\n(declare-fun y () Int)\n\
         (assert (<= 0 (- (* {} x) (* {} y))))\n\
         (assert (<= (- (* {} x) (* {} y)) {}))\n\
         (push)\n\
         (assert (<= 1 (- (* {} x) (* {} y))))\n\
         (assert (<= (- (* {} x) (* {} y)) {s}))\n\
         (check-sat)\n\
         (pop)\n\
         (check-sat)\n",
        273 * s,
        245 * s + 1,
        273 * s,
        245 * s + 1,
        s - 1,
        273 * s + 1,
        245 * s,
        273 * s + 1,
        245 * s
    );
    assert_eq!(verdicts(&script), ["unsat", "sat"]);
}

/// The refutation is found however the bounds are written – the rows
/// negated, a bound through a negated `>` – and the popped script is
/// satisfiable again.
#[test]
fn the_writing_of_the_bounds_does_not_matter() {
    let s = 10_000_000u128;
    let (a, b, w) = (273 * s, 245 * s, s);
    let script = format!(
        "(set-logic QF_LIA)\n\
         (declare-fun x () Int)\n(declare-fun y () Int)\n\
         (push)\n\
         (assert (<= (- (* {} y) (* {a} x)) 0))\n\
         (assert (>= (- (* {} y) (* {a} x)) (- {})))\n\
         (assert (>= (- (* {} x) (* {b} y)) 1))\n\
         (assert (not (> (- (* {} x) (* {b} y)) {w})))\n\
         (check-sat)\n\
         (pop)\n\
         (check-sat)\n",
        b + 1,
        b + 1,
        w - 1,
        a + 1,
        a + 1
    );
    assert_eq!(verdicts(&script), ["unsat", "sat"]);
}
