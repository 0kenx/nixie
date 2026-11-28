//! Issue #50: an unpinned set with **integer** elements no longer pays a
//! case split per complete assignment for each of its witnesses'
//! disequalities.
//!
//! # The shape
//!
//! A state variable `done` (a `Set Int`), `Next == (\E self \in Node :
//! Step(self)) \/ (done' = done)`, `Node = {1, 2}`, under a lasso search:
//! every pair `(done@k, {1})` mints an extensionality witness `k` with
//! `(k ∈ done@k) ⊕ (= k 1)`, and the arithmetic layer gives `k` its
//! trichotomy atoms `(< 1 k)`, `(> 1 k)`, and the same around `2`. The SAT
//! core committed those inconsistently – `(= k 2)` with `(> 2 k)`, two
//! equalities, a pin against an order atom – and each inconsistency was
//! refuted only at the final check, two literals at a time: the two-step
//! lasso query below took 4.2 M decisions and 16 k conflicts (74 s, release)
//! to answer `sat`, and the checker's 2 000-conflict budget made it
//! `Unknown`.
//!
//! # The fix
//!
//! The witnesses' **bounds** decide their atoms eagerly
//! (`nixie-solver/src/solver/theory_manager/pin_propagation.rs`), armed
//! where the QF_UFIDL bound-propagation channel is and for every problem
//! with a set or bag term, and acting on the `set-ext` witnesses alone:
//!
//! * after a pin or an order atom on a witness, the arithmetic tracker's
//!   bounds on it – each recorded by one atom – re-evaluate every atom over
//!   witnesses: a one-variable atom by the range its coefficient gives the
//!   interval, an arrangement atom between two bounded witnesses by their
//!   box; an atom the whole box decides is propagated **now**, with the
//!   bounding atoms as its reasons;
//! * crossed bounds are a conflict by the two bounding atoms, and so is an
//!   atom already assigned the other way.
//!
//! Sound in both directions: each clause `¬B₁ ∨ … ∨ ¬Bₘ ∨ A` is a tautology
//! of arithmetic over the cited atoms (interval arithmetic, nothing assumed
//! about integrality), and a conflict is the empty clause over such atoms.
//!
//! The `k` of the small shapes below is a plain variable, not a `set-ext`
//! witness: they pin the shapes' verdicts, which the ordinary path also
//! reaches; the lasso query is the one that exercises the channel.

use nixie_solver::Context;

fn verdicts(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script).expect("script must execute")
}

fn conflicts_of(stats: &str) -> u64 {
    let after = stats
        .split(":conflicts ")
        .nth(1)
        .expect("a conflicts field");
    after
        .split_whitespace()
        .next()
        .expect("a number")
        .parse()
        .expect("a count")
}

/// The two-step lasso query itself: `sat` within the 2 000-conflict budget,
/// in a few thousand decisions. Before the fix: `unknown` at the budget
/// after 4.2 M decisions.
#[test]
fn a_lasso_over_integer_set_elements_is_decided_within_the_budget() {
    let mut ctx = Context::new();
    ctx.set_max_conflicts(2000);
    let out = ctx
        .execute_script(include_str!("fixtures/tla_lasso_integer_set_elements.smt2"))
        .expect("the query executes");
    assert_eq!(out, vec!["sat".to_string()]);
    // 98 on the landing; the bound leaves room for search-path changes
    // elsewhere and still bars the storm (16 k).
    assert!(
        conflicts_of(&ctx.get_statistics()) < 1_000,
        "{}",
        ctx.get_statistics()
    );
}

/// A pin against an order atom on the same witness is refuted where the
/// second atom is assigned – `unsat`, with the order atom on either side of
/// the pin and in either order.
#[test]
fn a_pin_against_an_order_atom_is_unsat() {
    for script in [
        // The pin, then `k < 2`.
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (= k 2))
         (assert (> 2 k))
         (assert (set.member k d))
         (check-sat)",
        // `k < 2`, then the pin.
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (> 2 k))
         (assert (= k 2))
         (assert (not (set.member k d)))
         (check-sat)",
        // Through the trichotomy atoms, with no pin at all: `not (< 1 k)` is
        // `k <= 1` and `not (> 2 k)` is `k >= 2` – the storm's own shape.
        "(set-logic ALL)
         (declare-const k Int)
         (assert (or (= k 1) (> 1 k) (< 1 k)))
         (assert (or (= k 2) (> 2 k) (< 2 k)))
         (assert (not (= k 1)))
         (assert (not (< 1 k)))
         (assert (not (> 2 k)))
         (check-sat)",
    ] {
        assert_eq!(verdicts(script), vec!["unsat".to_string()], "{script}");
    }
}

/// Two pins of one witness to two numerals: `unsat`, in either order; and
/// the consistent arrangements are `sat` – the propagations force nothing
/// that is not forced.
#[test]
fn two_pins_are_unsat_and_consistent_arrangements_are_sat() {
    for script in [
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (= k 2))
         (assert (not (set.member k d)))
         (assert (= k 1))
         (check-sat)",
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (= k 1))
         (assert (set.member k d))
         (assert (= k 2))
         (check-sat)",
    ] {
        assert_eq!(verdicts(script), vec!["unsat".to_string()], "{script}");
    }
    for script in [
        // The pin's own order atoms: `1 < k`, `not (2 > k)`.
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (= k 2))
         (assert (< 1 k))
         (assert (not (> 2 k)))
         (assert (set.member k d))
         (check-sat)",
        // A disequality witness told apart from both elements, below them:
        // `2 > k`.
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (or (= k 1) (> 1 k) (< 1 k)))
         (assert (or (= k 2) (> 2 k) (< 2 k)))
         (assert (not (= k 1)))
         (assert (not (= k 2)))
         (assert (> 2 k))
         (assert (set.member k d))
         (check-sat)",
        // The same, above them: `2 < k`.
        "(set-logic ALL)
         (declare-const k Int)
         (declare-const d (Set Int))
         (assert (or (= k 1) (> 1 k) (< 1 k)))
         (assert (or (= k 2) (> 2 k) (< 2 k)))
         (assert (not (= k 1)))
         (assert (not (= k 2)))
         (assert (< 2 k))
         (assert (set.member k d))
         (check-sat)",
    ] {
        assert_eq!(verdicts(script), vec!["sat".to_string()], "{script}");
    }
}
