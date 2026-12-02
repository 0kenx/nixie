//! Issue #120: an equality-`ite` lookup table read at a constant is refuted
//! by the bounds on its result, at the root.
//!
//! # The shape
//!
//! The table `(ite (= q k₁) v₁ (ite (= q k₂) v₂ … d))` is flattened to one
//! result `r` with the rows `(= q kᵢ) ⇒ (= r vᵢ)` and the default.  A bound
//! on `r` that excludes a row's value refutes that row's equality, and
//! `r < 0` with every `vᵢ ≥ 0` refutes all of them and the default's – the
//! arithmetic solver had each bound the moment its atom was asserted, and
//! nothing read the equality atoms against it.  Each row was decided,
//! refuted at the final check, and its unit learned after a full re-descent
//! of the vocabulary: 50 656 decisions at 40 rows, 158 276 at 80, 817 736 at
//! 160 (z3 decides nothing), and the publication certificate's
//! 100 000-decision budget turned that into `unknown` for the quantified
//! points of #82 at n ≥ 80.
//!
//! # The fix
//!
//! The equality-to-numeral atoms of every term outside the set and bag
//! reductions are propagated from the arithmetic tracker's single-atom
//! bounds on it (`nixie-solver/src/solver/theory_manager/pin_propagation.rs`):
//! `r < 0` propagates `¬(= r vᵢ)` for every row at once, the rows' clauses
//! give `¬(= q kᵢ)`, and the default's clause is refuted – at the root, with
//! no decision.

use nixie_solver::Context;

/// The table read at `q` with the rows `k₀ … kₙ₋₁` and the image `0 … n − 1`.
fn table(n: usize) -> String {
    let mut body = String::from("0");
    for i in (0..n).rev() {
        body = format!("(ite (= {} q) {i} {body})", 1000 + i);
    }
    body
}

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script).expect("script must execute")
}

/// The issue's reproducer: `unsat` with no search, at every size the issue
/// measured.  Before: 50 656 / 158 276 / 817 736 decisions.
#[test]
fn a_table_read_below_its_image_is_refuted_at_the_root() {
    for n in [40usize, 80, 160] {
        let mut ctx = Context::new();
        ctx.set_max_decisions(1);
        let out = ctx
            .execute_script(&format!(
                "(set-logic UFLIA)
                 (declare-const q Int)
                 (assert (not (>= {} 0)))
                 (check-sat)",
                table(n)
            ))
            .expect("the script executes");
        assert_eq!(out, vec!["unsat".to_string()], "n = {n}");
        assert_eq!(
            ctx.stats().decisions,
            0,
            "n = {n}: decided without a decision"
        );
    }
}

/// The satisfiable siblings keep their verdicts: the propagation forces
/// nothing the bounds do not.
#[test]
fn the_satisfiable_siblings_stay_sat() {
    for script in [
        // The default is negative: `q` outside the keys reads it.
        "(set-logic UFLIA)
         (declare-const q Int)
         (assert (not (>= (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) 2 -1))) 0)))
         (check-sat)",
        // One row is negative: `q` is that row's key.
        "(set-logic UFLIA)
         (declare-const q Int)
         (assert (not (>= (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) -2 0))) 0)))
         (check-sat)",
        // Every row is non-negative and so is the read.
        "(set-logic UFLIA)
         (declare-const q Int)
         (assert (>= (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) 2 0))) 0))
         (check-sat)",
        // `q` is bounded away from the keys and the default is negative.
        "(set-logic UFLIA)
         (declare-const q Int)
         (assert (>= q 2000))
         (assert (not (>= (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) 2 -1))) 0)))
         (check-sat)",
        // `q` is pinned to the key of row 2, and the read is 2.
        "(set-logic UFLIA)
         (declare-const q Int)
         (assert (= q 1002))
         (assert (= (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) 2 0))) 2))
         (check-sat)",
        // The read is negative under a guard that is false.
        "(set-logic UFLIA)
         (declare-const q Int)
         (declare-const p Bool)
         (assert (=> p (< (ite (= 1000 q) 0 (ite (= 1001 q) 1 (ite (= 1002 q) 2 0))) 0)))
         (assert (not p))
         (check-sat)",
    ] {
        assert_eq!(run(script), vec!["sat".to_string()], "{script}");
    }
}

/// A bound established by a decision refutes the rows the same way: of two
/// non-negative tables one read must be negative, and each branch is
/// refuted the moment it is taken.
#[test]
fn a_bound_established_by_a_decision_refutes_the_rows() {
    let mut ctx = Context::new();
    ctx.set_max_decisions(20);
    let out = ctx
        .execute_script(&format!(
            "(set-logic UFLIA)
             (declare-const q Int)
             (declare-const w Int)
             (assert (or (< {} 0) (< {} 0)))
             (check-sat)",
            table(40),
            table(40).replace("q)", "w)")
        ))
        .expect("the script executes");
    assert_eq!(out, vec!["unsat".to_string()]);
    assert!(ctx.stats().decisions <= 2, "{}", ctx.get_statistics());
}

/// The quantified points of #82: the published-model certificate's
/// unnamed-region query is the same table read, and `sat` is published at
/// every size (before: `unknown` at n ≥ 80, under the certificate's
/// 100 000-decision budget).
#[test]
fn the_quantified_points_are_published_at_every_size() {
    for n in [80usize, 160, 320] {
        let mut script = String::from(
            "(set-logic UFLIA)
             (declare-fun f (Int) Int)
             (assert (forall ((x Int)) (! (>= (f x) 0) :pattern ((f x)))))\n",
        );
        for i in 0..n {
            script.push_str(&format!(
                "(declare-const c{i} Int) (assert (= (f c{i}) {i}))\n"
            ));
        }
        script.push_str("(check-sat)");
        assert_eq!(run(&script), vec!["sat".to_string()], "n = {n}");
    }
}
