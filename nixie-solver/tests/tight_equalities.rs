//! End-to-end pins for the tight difference constraints' batch equalities
//! (issue #118): what the graph proves, what it must leave alone, and that
//! a popped edge leaves it.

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

/// `x₀ ≤ x₁ ≤ … ≤ xₙ₋₁`, closing the cycle with `xₙ₋₁ ≤ x₀` when `close`.
fn bounds(n: usize, close: bool) -> String {
    let mut s = String::new();
    for i in 0..n - 1 {
        s.push_str(&format!("(assert (<= x{i} x{}))\n", i + 1));
    }
    if close {
        s.push_str(&format!("(assert (<= x{} x0))\n", n - 1));
    }
    s
}

fn declares(n: usize) -> String {
    (0..n)
        .map(|i| format!("(declare-const x{i} Int)\n"))
        .collect()
}

/// `f : Int → Int`.
const F: &str = "(declare-fun f (Int) Int)\n";

/// A closed cycle of bounds forces every member equal, so `f(x₀) ≠ f(xₙ₋₁)`
/// is refuted by congruence alone – without a simplex probe per pair.
#[test]
fn a_closed_cycle_of_bounds_refutes_the_congruence() {
    for n in [2usize, 3, 8, 40, 200] {
        let script = format!(
            "(set-logic QF_UFIDL)\n{F}{}{}(assert (not (= (f x0) (f x{}))))\n(check-sat)\n",
            declares(n),
            bounds(n, true),
            n - 1
        );
        assert_eq!(verdicts(&script), ["unsat"], "n = {n}");
    }
}

/// A one-way chain forces nothing: the model may put every member at the
/// same value, and `f(x₀) ≠ f(xₙ₋₁)` is satisfiable all the same.
#[test]
fn a_one_way_chain_proves_no_equality() {
    for n in [2usize, 8, 40] {
        let script = format!(
            "(set-logic QF_UFIDL)\n{F}{}{}(assert (not (= (f x0) (f x{}))))\n(check-sat)\n",
            declares(n),
            bounds(n, false),
            n - 1
        );
        assert_eq!(verdicts(&script), ["sat"], "n = {n}");
    }
}

/// Unrelated variables at the cycle's value are not in its component:
/// `f(y) ≠ f(x₀)` stays satisfiable beside a cycle that refutes
/// `f(x₁) ≠ f(x₀)`.
#[test]
fn an_unrelated_same_valued_variable_is_not_merged() {
    let script = format!(
        "(set-logic QF_UFIDL)\n{F}{}(declare-const y Int)\n\
         (assert (= y 0))\n\
         (assert (<= x0 0))\n\
         {}\n\
         (assert (not (= (f x0) (f x1))))\n\
         (check-sat)\n\
         (pop)\n",
        declares(4),
        bounds(4, true)
    );
    // A cycle at the value 0 beside `y = 0`: the cycle's members are
    // merged, `y` is not, and the refutation of `f(x0) = f(x1)`'s negation
    // needs only the cycle.
    let script = script.replace("(pop)\n", "");
    assert_eq!(verdicts(&script), ["unsat"]);
    let script = format!(
        "(set-logic QF_UFIDL)\n{F}{}(declare-const y Int)\n\
         (assert (= y 0))\n\
         (assert (<= x0 0))\n\
         {}\n\
         (assert (not (= (f y) (f x0))))\n\
         (check-sat)\n",
        declares(4),
        bounds(4, true)
    );
    assert_eq!(verdicts(&script), ["sat"], "y is not proved equal to x0");
}

/// A tight cycle with a nonzero offset fixes a *difference*, not an
/// equality: `x₀ − x₁ ≤ 1 ∧ x₁ − x₀ ≤ −1` makes `x₁ = x₀ − 1`, and
/// `f(x₀) ≠ f(x₁)` is satisfiable.
#[test]
fn a_fixed_offset_is_not_an_equality() {
    let script = format!(
        "(set-logic QF_UFIDL)\n{F}{}\
         (assert (<= (- x0 x1) 1))\n\
         (assert (<= (- x1 x0) (- 1)))\n\
         (assert (not (= (f x0) (f x1))))\n\
         (check-sat)\n\
         (get-value (x0 x1))\n",
        declares(2)
    );
    assert_eq!(verdicts(&script), ["sat"]);
}

/// The equality lives and dies with its edges: closing the cycle inside a
/// scope refutes `f(x₀) ≠ f(xₙ₋₁)` there, and the popped script is
/// satisfiable again.
#[test]
fn popping_the_closing_edge_withdraws_the_equality() {
    let script = format!(
        "(set-logic QF_UFIDL)\n{F}{}\n\
         (push)\n\
         {}\n\
         (assert (not (= (f x0) (f x11))))\n\
         (check-sat)\n\
         (pop)\n\
         (assert (not (= (f x0) (f x11))))\n\
         (check-sat)\n",
        declares(12),
        bounds(12, true)
    );
    assert_eq!(verdicts(&script), ["unsat", "sat"]);
}

/// A refutation that needs the cycle *and* a bound on a member: the
/// merge's explanation expands to the original inequalities, so a later
/// conflict citing the merge resolves against them (no lost premise, no
/// dangling literal).
#[test]
fn a_conflict_through_the_merged_class_names_the_bounds() {
    let script = format!(
        "(set-logic QF_UFIDL)\n{F}{}\
         (declare-const g Int)\n\
         {}\n\
         (assert (>= x0 5))\n\
         (assert (<= x7 4))\n\
         (assert (= (f x0) g))\n\
         (assert (not (= (f x7) g)))\n\
         (check-sat)\n",
        declares(8),
        bounds(8, true)
    );
    // x0 >= 5 and x7 <= 4 contradict through the cycle's equalities.
    assert_eq!(verdicts(&script), ["unsat"]);
    // Break the cycle in the middle (x₃ ≤ x₄ gone) and the same bounds are
    // satisfiable: x₀ … x₃ ≥ 5, x₄ … x₇ ≤ 4, two chains.
    let script = script.replace("(assert (<= x3 x4))\n", "");
    assert_eq!(verdicts(&script), ["sat"]);
}
