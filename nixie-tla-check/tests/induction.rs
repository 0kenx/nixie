//! k-induction over the state invariants (issue #156): a proof at a small
//! `k` ends the sweep, and nothing the bounded check established is lost.
//!
//! The sweep is the base case; at every depth `k` it has checked, the
//! inductive step asks whether `k` transitions out of **any** state that
//! satisfies the invariants end in one that does not, over pairwise
//! distinct states. `Unsat` there is a proof for every reachable state, and
//! the sweep stops instead of unrolling to the bound: a two-counter
//! specification with an inductive invariant took 265 s at length 40 and
//! timed out at 80; both are a fraction of a second now. A refuted or
//! undecided step costs one bounded query and the sweep goes on exactly as
//! before – a violation is still found at its step.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, Verification};

fn prepared(src: &str, inv: &str, tm: &mut TermManager) -> Bmc {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    Bmc::prepare(&spec, module, "Init", "Next", inv, &[], tm).expect("prepares")
}

fn check(src: &str, inv: &str, depth: u32) -> (Outcome, Option<u32>, Option<Verification>) {
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, inv, &mut tm);
    let out = bmc.check(depth, &mut tm).expect("checks");
    (out, bmc.induction_proof(), bmc.verification().cloned())
}

fn counters(n: usize) -> String {
    let vs: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
    let init: Vec<String> = (0..n).map(|i| format!("x{i} = 0")).collect();
    let next: Vec<String> = (0..n)
        .map(|i| {
            let conj: Vec<String> = (0..n)
                .map(|j| {
                    if i == j {
                        format!("x{j}' = x{j} + 1")
                    } else {
                        format!("x{j}' = x{j}")
                    }
                })
                .collect();
            format!("({})", conj.join(" /\\ "))
        })
        .collect();
    let inv: Vec<String> = (0..n).map(|i| format!("x{i} >= 0")).collect();
    format!(
        "---- MODULE C{n} ----\nEXTENDS Integers\nVARIABLES {}\nInit == {}\nNext == {}\nInv == {}\nBad == x0 < 3\nLate == x0 <= 10\n====\n",
        vs.join(", "),
        init.join(" /\\ "),
        next.join(" \\/ "),
        inv.join(" /\\ ")
    )
}

/// An inductive invariant is proved at `k = 1`, at any length, and the
/// counterexample behind a proof is none: the verification is not a replay.
#[test]
fn an_inductive_invariant_is_proved_at_k_one() {
    for n in [1usize, 2] {
        let src = counters(n);
        for depth in [1u32, 20, 60] {
            let (out, k, ver) = check(&src, "Inv", depth);
            assert_eq!(
                out,
                Outcome::NoViolationWithin(depth),
                "n={n} depth={depth}"
            );
            assert_eq!(k, Some(1), "n={n} depth={depth}");
            assert_eq!(ver, None, "n={n} depth={depth}: no trace behind a proof");
        }
    }
}

/// A violated invariant is found at its step with the same trace as before:
/// the base case runs at each depth before the step is asked, and the step
/// is refuted at every `k` (the counters leave any bound).
#[test]
fn a_violation_is_found_at_its_step_and_nothing_is_proved() {
    let src = counters(2);
    let (out, k, ver) = check(&src, "Bad", 10);
    assert_eq!(out, Outcome::Violation { step: 3 }, "{out:?}");
    assert_eq!(k, None);
    assert_eq!(ver, Some(Verification::Replayed));
    let (out, k, ver) = check(&src, "Late", 20);
    assert_eq!(out, Outcome::Violation { step: 11 }, "{out:?}");
    assert_eq!(k, None);
    assert_eq!(ver, Some(Verification::Replayed));
}

/// The step is asked over arbitrary states, not the reachable ones: `x = 0`
/// holds initially and is broken by the first step, so the sweep finds the
/// violation at step 1 and no step is asked; `x <= 10` holds for eleven
/// steps and the step is refuted at every depth before the sweep reaches
/// the violation.
#[test]
fn the_step_is_about_every_state_not_the_reachable_ones() {
    let src = "---- MODULE S ----\nEXTENDS Integers\nVARIABLES x\nInit == x = 0\nNext == x' = x + 1\nInv0 == x = 0\nLate == x <= 10\n====\n";
    let (out, k, _) = check(src, "Inv0", 5);
    assert_eq!(out, Outcome::Violation { step: 1 }, "{out:?}");
    assert_eq!(k, None);
    let (out, k, _) = check(src, "Late", 5);
    // Within five steps the invariant holds and the step is refuted at
    // each: the bound's answer, unproved.
    assert_eq!(out, Outcome::NoViolationWithin(5), "{out:?}");
    assert_eq!(k, None);
}

/// A proof of the invariant says nothing about behaviours running the full
/// length: with deadlock checking off, a specification whose behaviours stop
/// short is still `ExecutionsTooShort`, the remaining transitions asserted
/// for the question.
#[test]
fn a_proof_keeps_the_length_question() {
    let src = "---- MODULE Short ----\nEXTENDS Integers\nVARIABLES x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x >= 0\n====\n";
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, "Inv", &mut tm);
    bmc.set_check_deadlocks(false);
    let out = bmc.check(10, &mut tm).expect("checks");
    assert_eq!(out, Outcome::ExecutionsTooShort, "{out:?}");
    assert_eq!(bmc.induction_proof(), Some(1));
}

/// An action invariant has no k-induction argument here: the sweep unrolls
/// to the bound as before.
#[test]
fn an_action_invariant_is_not_inducted() {
    let src = "---- MODULE A ----\nEXTENDS Integers\nVARIABLES x\nInit == x = 0\nNext == x' = x + 1\nStepInv == x' > x\n====\n";
    let (out, k, _) = check(src, "StepInv", 4);
    assert_eq!(out, Outcome::NoViolationWithin(4), "{out:?}");
    assert_eq!(k, None);
}

/// The step query gets the sweep's conflict budget, capped: a budget the
/// step cannot settle in is `Undecided`, and the sweep goes on to the
/// bound's answer rather than claiming or stalling.
#[test]
fn an_undecided_step_leaves_the_sweep_its_answer() {
    let src = counters(2);
    let mut tm = TermManager::new();
    let mut bmc = prepared(&src, "Inv", &mut tm);
    // One conflict: neither the base query nor the step can finish in it.
    bmc.set_conflict_limit(1);
    let out = bmc.check(5, &mut tm).expect("checks");
    assert!(matches!(out, Outcome::Unknown(_)), "{out:?}");
    assert_eq!(bmc.induction_proof(), None);
}

/// A deadlock is still found at its step under the one-query pass: the
/// prefix of the full length is unsatisfiable here, and the scan locates
/// the first step nothing continues from.
#[test]
fn a_deadlock_is_found_after_a_proof_of_the_invariant() {
    let src = "---- MODULE D ----\nEXTENDS Integers\nVARIABLES x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x >= 0\n====\n";
    let (out, k, _) = check(src, "Inv", 6);
    assert_eq!(out, Outcome::Deadlock { step: 2 }, "{out:?}");
    assert_eq!(k, Some(1));
}
