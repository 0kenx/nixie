//! Regression tests for the too-big `IntConst` linear abstraction (2026-09).
//!
//! The linear parser used to reject any atom mentioning an integer constant
//! outside `i64` (`18446744073709551616` = 2^64), and the
//! `arith_atoms_need_theory` pre-search gate then answered `Unknown` for the
//! *whole goal* – even when the refutation never touched the constant.  Every
//! Verus encoding pins `(uHi 64) = 2^64` (the unsigned upper bound of a
//! 64-bit word), so the entire UFBVDTNIA/UFDTNIA/UFDTLIA Verus families were
//! instant-`unknown` before this fix, with the actual goal often a pure
//! bit-vector identity the solver could refute in milliseconds.
//!
//! The fix abstracts a too-big `IntConst` to its own **shared opaque tableau
//! column** (`extract_linear_terms`): every occurrence of the same
//! hash-consed constant maps to one column, so the parsed system is the
//! original with that constant replaced by a fresh free variable.  That is
//!
//! * exact for **refutation**: a conflict over the column holds for *every*
//!   value of it, in particular the constant's true value, so `unsat` is
//!   sound – `Unsat`-of-abstracted ⇒ ∀c. Unsat ⇒ real `Unsat`;
//! * guarded for **models**: a `Sat` is only a model of the *abstracted*
//!   system (the column's value is some `Rational64`, not the constant), so
//!   `check_with_arith_refinement` accepts it exclusively through the
//!   `BigInt`-exact `model_certify` evaluation and keeps the honest
//!   `Unknown` otherwise (`arith_abstracted_big_const`).

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script)
        .expect("script should parse and run")
}

fn last_status(output: &[String]) -> &str {
    output
        .iter()
        .rev()
        .find(|line| {
            let t = line.trim();
            matches!(t, "sat" | "unsat" | "unknown")
        })
        .map(String::as_str)
        .unwrap_or("<no verdict>")
}

/// The minimal shape the old gate nuked: pinning a constant to 2^64 next to
/// an unrelated satisfiable constraint is `sat` (Z3 agrees); the model cannot
/// be `Rational64`-verified, so the honest verdict is `unknown` – but never a
/// wrong decisive one.
#[test]
fn big_const_pin_alone_is_never_wrong() {
    let output = run(r#"
        (set-logic UFLIA)
        (declare-const x Int)
        (assert (= x 18446744073709551616))
        (assert (> x 0))
        (check-sat)
    "#);
    assert_ne!(last_status(&output), "unsat");
}

/// A goal refuted through the *abstracted column itself*: `x = 2^64` and
/// `x > 2^64` conflict identically over the column, so the abstraction's
/// refutation is the real one.
#[test]
fn big_const_self_conflict_is_unsat() {
    let output = run(r#"
        (set-logic LIA)
        (declare-const x Int)
        (assert (= x 18446744073709551616))
        (assert (> x 18446744073709551616))
        (check-sat)
    "#);
    assert_eq!(last_status(&output), "unsat");
}

/// Two distinct big constants keep their disequality through the shared
/// columns: `2^64` and `2^64 + 1` are different columns, and `x` cannot
/// equal both.
#[test]
fn distinct_big_consts_conflict_is_unsat() {
    let output = run(r#"
        (set-logic LIA)
        (declare-const x Int)
        (assert (= x 18446744073709551616))
        (assert (= x 18446744073709551617))
        (check-sat)
    "#);
    assert_eq!(last_status(&output), "unsat");
}

/// The Verus shape: the `uHi` pins are units the refutation never needs.
/// The goal below is a pure bit-vector claim over `v` alone, decided
/// without any arithmetic on 2^64 – the old pre-search gate answered
/// `unknown` for exactly this file shape (both solvers: `unsat`).
#[test]
fn verus_uhi_pin_does_not_block_bv_refutation() {
    let output = run(r#"
        (set-logic UFBV)
        (declare-fun uHi (Int) Int)
        (declare-const v (_ BitVec 64))
        (assert (= (uHi 64) 18446744073709551616))
        (assert (= (bvor (bvand v (bvnot ((_ zero_extend 62) (_ bv3 2))))
                         ((_ zero_extend 63) (_ bv1 1)))
                   (bvadd (bvsub v ((_ zero_extend 61) (_ bv4 3)))
                          ((_ zero_extend 63) (_ bv1 1)))))
        (check-sat)
    "#);
    assert_eq!(last_status(&output), "unsat");
}

/// The abstraction must not weaken ordinary arithmetic: a constraint set
/// that is genuinely satisfiable only through the constant's true value
/// stays honest (`unknown`, never a fabricated `sat`, never a false
/// `unsat`).  `x < 5 ∧ x > 2^64` is unsat in the integers; the abstracted
/// system has a model (column := 0, x := 1), so the expected verdict is the
/// gated one.
#[test]
fn big_const_bounds_gap_is_honest() {
    let output = run(r#"
        (set-logic LIA)
        (declare-const x Int)
        (assert (< x 5))
        (assert (> x 18446744073709551616))
        (check-sat)
    "#);
    // Never a wrong decisive answer: z3 says unsat, the abstraction cannot
    // express it, so `unknown` is the only sound verdict available here.
    assert_ne!(last_status(&output), "sat");
}

/// Ordinary `i64`-range arithmetic is untouched: the constant still folds
/// into the tableau's additive term.  (Constants near `i64::MAX` hit a
/// *pre-existing* `Rational64` overflow in debug builds – unrelated to the
/// abstraction – so this uses a 2^62-range value.)
#[test]
fn small_consts_still_fold() {
    let output = run(r#"
        (set-logic LIA)
        (declare-const x Int)
        (assert (= x 4611686018427387903))
        (assert (= x 4611686018427387903))
        (assert (> x 4611686018427387902))
        (check-sat)
    "#);
    assert_eq!(last_status(&output), "sat");
}

/// Scope consistency: the abstraction flag is snapshot/restored by
/// `push`/`pop`, so a big constant pinned inside a popped scope stops
/// gating later `sat` verdicts.
#[test]
fn big_const_scope_round_trip() {
    let output = run(r#"
        (set-logic LIA)
        (declare-const x Int)
        (push 1)
        (assert (= x 18446744073709551616))
        (assert (> x 18446744073709551616))
        (check-sat)
        (pop 1)
        (assert (> x 0))
        (check-sat)
    "#);
    let verdicts: Vec<&str> = output
        .iter()
        .filter_map(|l| match l.trim() {
            "sat" | "unsat" | "unknown" => Some(l.trim()),
            _ => None,
        })
        .collect();
    assert_eq!(verdicts, vec!["unsat", "sat"]);
}

/// A `sat` over the big-constant abstraction in a MIXED `Int`/`Real` goal
/// with Real literals publishes when (and only when) the model certifies
/// against the original assertions.
///
/// The certifier's ground path used to decline any goal carrying a
/// `RealConst` literal (`harvest`'s vocabulary had no arm for it), so every
/// mixed LIRA instance with a wide constant answered `unknown` on the `sat`
/// side however good its model – the gap survey's biggest single
/// certification class (16 of 156 members, seeds 20261000–02).  The widened
/// ground path evaluates `Int` promoted to `BigRational`, exactly: `xr = 0`
/// satisfies `xr/2 < 3/4` and `xi = 0` satisfies `xi + 2^63 > 0` under the
/// ORIGINAL constant, so the verdict is `sat` (z3 agrees).
#[test]
fn big_const_mixed_real_goal_certifies_sat() {
    let out = run("(set-logic QF_LIRA)
         (declare-const xr Real)
         (declare-const xi Int)
         (assert (> (+ xi 9223372036854775808) 0))
         (assert (< (* xr (/ 1 2)) (/ 3 4)))
         (check-sat)");
    assert_eq!(last_status(&out), "sat");
}

/// The same widened path must not publish a model that fails certification:
/// the abstraction's column is free to take any `Rational64` value, and the
/// original assertion (evaluated `BigInt`-exact under the model) is the
/// arbiter.  This goal is UNSAT (`xr/2 = 3/4` forces `xr = 3/2`, which
/// contradicts `xr < 3/4`): no model can certify, and the abstraction's
/// exact-for-refutation direction decides `unsat` (z3 agrees; the widened
/// certifier does not touch the refutation path).
#[test]
fn big_const_mixed_unsat_goal_refutes_through_the_abstraction() {
    let out = run("(set-logic QF_LIRA)
         (declare-const xr Real)
         (declare-const xi Int)
         (assert (> (+ xi 9223372036854775808) 0))
         (assert (= (* xr (/ 1 2)) (/ 3 4)))
         (assert (< xr (/ 3 4)))
         (check-sat)");
    assert_eq!(last_status(&out), "unsat");
}

// ========  ========
// The order rows between wide literals are gone.  The encoder used to inject
// one signed strict row per pair of distinct too-big `IntConst` columns
// (`c_i < c_j`, a unit clause, up to 256 literals) so that two free columns
// stayed apart; since the columns are pinned to their exact values
// (`ArithSolver::pin_int_const`, at every assert and replay of a row that
// mentions them) the rows are tautologies the search propagates for nothing:
// quadratic in the literals on an input that is decided at zero conflicts.
// Below, the pins are the whole of the distinctness argument.
// ========  ========

/// The issue's series: `x < 2^64 + i` for `i = 0 … n−1` is `sat` at zero
/// decisions and zero conflicts, and the propagations are the `n` assertions
/// – one per row – where the pair rows made them `n + n(n−1)/2` (36 / 136 /
/// 528 at 8 / 16 / 32).
#[test]
fn wide_literal_order_rows_are_gone_and_propagations_are_linear() {
    const TWO_64: u128 = 1u128 << 64;
    for n in [8u64, 16, 32] {
        let mut script = String::from("(set-logic QF_LIA)\n(declare-const x Int)\n");
        for i in 0..n {
            script.push_str(&format!("(assert (< x {}))\n", TWO_64 + u128::from(i)));
        }
        script.push_str("(check-sat)\n");
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&script)
            .expect("script should parse and run");
        assert_eq!(
            last_status(&out),
            "sat",
            "n = {n}: every bound holds at x = 0"
        );
        let stats = ctx.stats();
        assert_eq!(stats.decisions, 0, "n = {n}: decided without search");
        assert_eq!(stats.conflicts, 0, "n = {n}: decided without search");
        assert_eq!(
            stats.propagations, n,
            "n = {n}: one propagation per assertion; a pair row per pair of literals is the quadratic regression"
        );
    }
}

/// The pins alone carry every verdict the pair rows used to be emitted over:
/// positive and negative wide literals in one row, a wide `Int` beside a wide
/// `Real` (a mixed row), `n` variables each pinned to its own literal and
/// compared, the re-assertion of a literal after a `pop`, and the unsat twin
/// of each.  Verdicts are z3's; the models are read back exactly.
#[test]
fn wide_literal_verdicts_hold_through_the_pins_alone() {
    const TWO_64: u128 = 1u128 << 64;
    let lira = format!(
        "(set-logic QF_LIRA)\n(declare-const x Int)\n(declare-const y Int)\n\
         (declare-const xi Int)\n(declare-const xr Real)\n\
         (assert (= x {}))\n(assert (= y (- {})))\n(assert (= xi {TWO_64}))\n\
         (assert (= xr (+ {TWO_64} (/ 1 2))))\n",
        TWO_64 + 5,
        TWO_64 + 7
    );
    // x = 2^64+5, y = −(2^64+7): x + y = −2 holds, x + y = −3 does not.
    // xr = 2^64 + 1/2, xi = 2^64: xi < xr holds, xr < xi does not.
    for (assertion, expected) in [
        ("(assert (= (+ x y) -2))", "sat"),
        ("(assert (= (+ x y) -3))", "unsat"),
        ("(assert (< xi xr))", "sat"),
        ("(assert (< xr xi))", "unsat"),
    ] {
        let out = run(&format!(
            "{lira}{assertion}\n(check-sat)\n(get-value (x y xr))"
        ));
        assert_eq!(last_status(&out), expected, "{assertion}");
        if expected == "sat" {
            // xr prints as its exact half-integer form, `(* (/ 1 2) 2^65+1)`.
            let joined = out.join(" ");
            for fragment in [
                "(x 18446744073709551621)",
                "(y -18446744073709551623)",
                "36893488147419103233",
            ] {
                assert!(
                    joined.contains(fragment),
                    "the pinned columns publish their exact values ({fragment} missing): {out:?}"
                );
            }
        }
    }
    // x0 … x7 pinned to 2^64 … 2^64+7: x0 + 7 = x7 holds, x0 = x7 does not.
    let mut related = String::from("(set-logic QF_LIA)\n");
    for i in 0..8u128 {
        related.push_str(&format!(
            "(declare-const x{i} Int)\n(assert (= x{i} {}))\n",
            TWO_64 + i
        ));
    }
    for (assertion, expected) in [("(= (+ x0 7) x7)", "sat"), ("(= x0 x7)", "unsat")] {
        let out = run(&format!("{related}(assert {assertion})\n(check-sat)"));
        assert_eq!(last_status(&out), expected, "{assertion}");
    }
    // The re-assertion after a pop: the atom that mentions a literal next
    // pins it again, and a different literal is pinned in its place.
    let out = run(&format!(
        "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n(push 1)\n\
         (assert (= x {TWO_64}))\n(assert (= y {}))\n(assert (= x y))\n(check-sat)\n(pop 1)\n\
         (assert (= x {}))\n(assert (= y {TWO_64}))\n(check-sat)\n(get-value (x y))\n",
        TWO_64 + 1,
        TWO_64 + 1
    ));
    assert_eq!(last_status(&out), "sat");
    let joined = out.join(" ");
    assert!(
        joined.contains("(x 18446744073709551617)") && joined.contains("(y 18446744073709551616)"),
        "the popped literal leaves no trace on the re-pinned columns: {out:?}"
    );
    assert_eq!(
        out.iter().filter(|l| l.trim() == "unsat").count(),
        1,
        "x = 2^64 and x = 2^64+1 conflict inside the scope: {out:?}"
    );
}

/// The refutation over pinned columns explains itself without the pair rows:
/// the proof log of the mixed unsat goal replays to a valid proof.
#[test]
fn wide_literal_unsat_proof_replays_without_the_order_rows() {
    let mut log = std::env::temp_dir();
    log.push("nixie_big_const_unsat_proof.nixielog");
    let _ = std::fs::remove_file(&log);
    let mut ctx = Context::new();
    ctx.set_proof_log_path(Some(log.clone()));
    let out = ctx
        .execute_script(
            "(set-logic QF_LIRA)
             (declare-const xr Real)
             (declare-const xi Int)
             (assert (> (+ xi 9223372036854775808) 0))
             (assert (= (* xr (/ 1 2)) (/ 3 4)))
             (assert (< xr (/ 3 4)))
             (check-sat)",
        )
        .expect("script should parse and run");
    assert_eq!(last_status(&out), "unsat");
    let verdict = Context::verify_proof_log(&log).expect("the log replays");
    assert_eq!(
        format!("{verdict:?}"),
        "Valid",
        "the replayed refutation is valid"
    );
    let _ = std::fs::remove_file(&log);
}
