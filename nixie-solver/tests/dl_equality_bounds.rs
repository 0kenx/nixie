//! A difference-logic equality is defined by its two bounds (issue #150,
//! first half): with the `NIXIE_EQ2INEQ` knob on under a declared `QF_IDL`,
//! every numeric equality takes `(a = b) ↔ (a ≤ b ∧ a ≥ b)` over two
//! comparison atoms, and no strict one is minted for it.  This is Z3's
//! `arith.eq2ineq`, which its `setup_QF_IDL` sets; here it is a study arm,
//! off by default.  A trichotomy leaves the search two strict atoms per
//! equality to decide freely; a forced disequality then becomes one of two
//! bounds to falsify.
//!
//! The verdicts here all hold under either encoding – the clauses are
//! tautologies of a total order – so the first pins are about the answer
//! not moving on either arm; the last one is about the search, on a
//! conflict budget, which is a deterministic counter and not a clock.
use nixie_solver::{Context, SolverConfig};
use nixie_testcorpus::{read_bytes, require_path};

/// The context with the knob on.
fn context_with_bounds() -> Context {
    Context::with_config(SolverConfig {
        knobs: nixie_solver::SolverKnobs {
            eq_bounds: true,
            ..Default::default()
        },
        ..SolverConfig::default()
    })
}

/// `script`'s output lines, each with its runs of blanks folded to one.
fn run(script: &str) -> Vec<String> {
    run_with(context_with_bounds(), script)
}

/// The same on a context of the caller's choice.
fn run_with(mut context: Context, script: &str) -> Vec<String> {
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// Two steps of one unit each do not make three: a positive difference
/// equality under an implication the goal makes hold, an asserted one, and
/// the disequality they refute.  The satisfiable sibling moves the gap by
/// one.
fn ladder(logic: &str, gap: i32) -> String {
    format!(
        "(set-logic {logic})\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const p Bool)\n\
         (assert (<= 0 x))(assert (<= x 20))\n\
         (assert (= (- x y) 1))\n\
         (assert (=> p (= (- y z) 2)))\n\
         (assert p)\n\
         (assert (not (= (- x z) {gap})))\n\
         (check-sat)\n"
    )
}

#[test]
fn the_ladder_is_unsat_at_three_and_sat_at_four_on_every_logic_and_arm() {
    for logic in ["QF_IDL", "QF_LIA", "ALL"] {
        for with_bounds in [true, false] {
            let context = || {
                if with_bounds {
                    context_with_bounds()
                } else {
                    Context::new()
                }
            };
            let unsat = run_with(context(), &ladder(logic, 3));
            assert_eq!(unsat, ["unsat"], "{logic}, bounds {with_bounds}: {unsat:?}");
            let sat = run_with(context(), &format!("{}(get-model)\n", ladder(logic, 4)));
            assert_eq!(sat[0], "sat", "{logic}, bounds {with_bounds}: {sat:?}");
        }
    }
}

/// Asserted disequalities between differences – the queens shape – and a
/// `distinct`, each way round.
#[test]
fn asserted_disequalities_of_differences_answer_both_ways() {
    let defs = "(set-logic QF_IDL)\n\
        (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
        (assert (and (<= 0 x) (<= x 4)))(assert (and (<= 0 y) (<= y 4)))(assert (and (<= 0 z) (<= z 4)))\n\
        (assert (not (= (- x 1) (- y 2))))\n\
        (assert (not (= (+ x 3) (+ y 3))))\n";
    let sat = run(&format!(
        "{defs}(assert (distinct x z))\n(check-sat)\n(get-model)\n"
    ));
    assert_eq!(sat[0], "sat", "{sat:?}");
    // x ≠ y, y = z and x = z: a contradiction.
    let unsat = run(&format!(
        "{defs}(assert (= y z))(assert (= x z))\n(check-sat)\n"
    ));
    assert_eq!(unsat, ["unsat"], "{unsat:?}");
}

/// FNV-64 of the pinned instance's bytes, so a re-fetch that changes its
/// content does not silently run a different file.
const QLOCK_INDUCTION_FNV1A: u64 = 0x3eaa_8ab3_57e9_e2c2;

/// `qlock-4-10-32.induction`: 4,385 difference equalities, most under `ite`.
/// The trichotomy's strict atoms left the search wandering past 6,000
/// conflicts; with the bounds it is `sat` in 480.
#[test]
fn qlock_induction_is_decided_within_a_conflict_budget() {
    let path =
        require_path("smt-lib/non-incremental/QF_IDL/qlock/qlock-4-10-32.induction.cvc.smt2");
    let bytes = read_bytes("smt-lib/non-incremental/QF_IDL/qlock/qlock-4-10-32.induction.cvc.smt2");
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100_0000_01b3);
    }
    assert_eq!(
        hash, QLOCK_INDUCTION_FNV1A,
        "the pinned qlock instance's content changed"
    );
    let script = std::fs::read_to_string(&path).expect("reads the instance");
    let script = script.replace(
        "(check-sat)",
        "(set-option :max-conflicts 6000)\n(check-sat)",
    );
    let out = context_with_bounds()
        .execute_script(&script)
        .expect("executes");
    assert_eq!(
        out.iter().map(String::as_str).collect::<Vec<_>>(),
        ["sat"],
        "decided inside the budget"
    );
}
