//! The open ends of the relevancy arm (`NIXIE_SAT_RELEVANCY=2`, the typed
//! knob `SolverConfig::knobs::sat_relevancy`): the readers that met a
//! partial assignment where the plain search hands them a total one.  Each
//! test is one of the arm's red tests on `main` @ `0bc37a54`; each fix is
//! where its reader lives, and the study is
//! `agent/memory/studies/2026-12-11-relevancy-open-ends.md`.
//!
//! Under the arm a search stops when no clause is unsatisfied, leaving the
//! atoms nothing needs unassigned.  Seven readers took such an atom for
//! decided, or for decided *the other way*, or for a variable the epoch's
//! memo still calls irrelevant.  The tests run the arm explicitly: the
//! default run has the knob off.

use nixie_solver::{Context, SolverConfig};

/// A context whose solver searches under the arm (mode `2`: no completion).
fn relevancy_context() -> Context {
    let mut ctx = Context::new();
    let mut config: SolverConfig = ctx.solver_config().clone();
    config.knobs.sat_relevancy = 2;
    ctx.set_solver_config(config);
    ctx
}

fn run(script: &str) -> Vec<String> {
    relevancy_context()
        .execute_script(script)
        // A script that fails to run answers its error, and the caller's
        // assertion on the verdicts reports it.
        .unwrap_or_else(|e| vec![format!("error: {e}")])
        .into_iter()
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// The Boolean bridge reads an argument's **live** value.  `(not (>= x y))`
/// is the index of the second read, spelled as the negation of an atom the
/// search had assigned on an earlier descent and unassigned since: the
/// bridge read the polarity stamp – "set at some point" – merged the index
/// with `false` by it, and the conflict clause named a literal that was
/// not on the trail (the clause builder's debug net).  The argument is also
/// kept relevant now (it has no atom of its own: its variable is the one
/// its encoding names), so the search decides it before the final check.
#[test]
fn a_boolean_index_spelled_as_a_negation_is_read_by_its_live_value() {
    for mode in ["eager", "lazy"] {
        let script = format!(
            "(set-logic ALL)(set-option :theory-mode {mode})
            (declare-const x Int)(declare-const y Int)(declare-const a (Array Bool Int))
            (assert (= (select a (< x y)) 1))(check-sat)
            (push 1)(assert (= (select a (not (>= x y))) 2))(check-sat)(pop 1)(check-sat)"
        );
        assert_eq!(run(&script), ["sat", "unsat", "sat"], "{mode}");
    }
}

/// A string array that is one congruence class with its own store: the
/// search decided `b = (store (sf q0) 1 "issued")`, the datatype field
/// resolved the class through the cycle to `(store ((as const ..) "") 1
/// "issued")`, and `(get-model)` printed `b` as the bare constant – the
/// entry is a closed array value over strings, which the context's
/// "installed value" test did not admit (literal elements only), so it fell
/// to the class rendering, which carries no point across a cycle.  The
/// honesty net read the assertion false and the verdict was `unknown`.
#[test]
fn a_string_array_merged_with_its_own_store_prints_the_class_value() {
    let out = run("(set-logic ALL)
         (declare-datatype S ((mk (sl Int) (sf (Array Int String)))))
         (declare-fun b () (Array Int String))
         (declare-fun q0 () S)
         (declare-fun q1 () S)
         (assert (= q0 (mk 0 b)))
         (assert (= q1 (mk (+ (sl q0) 1) (store (sf q0) (+ (sl q0) 1) \"issued\"))))
         (check-sat)
         (get-value ((sl q1) (select (sf q1) 1) b))");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(
        out[1],
        "(((sl q1) 1) ((select (sf q1) 1) \"issued\") (b (store ((as const (Array Int String)) \"\") 1 \"issued\")))",
        "{out:?}"
    );
}

/// The token ring's deadlock query: the array numeric partition asked CDCL
/// for the arrangement of two extensionality witnesses the candidate
/// co-located.  The split atom is minted for the search to decide, and
/// under the arm its trichotomy lends it no relevance until assigned – so
/// it was left alone, the next candidate co-located the pair again, and the
/// round found the same pair already asked for and answered `unknown`
/// (exhaustion).  The split's equality is kept, as `refine_colocated_splits`
/// keeps its own; and a pair the e-graph keeps apart is no longer asked
/// for: the arithmetic model reads both at one value only because it has no
/// order atom yet, which is the model builder's to separate.  Taken from
/// `array_unrolling_store_alternatives.rs` (issue #191's reproducer).
const TOKEN_RING_DEADLOCK: &str = r#"(set-logic ALL)
(declare-fun active@1 () (Array Int Bool))
(declare-fun active@1$dom () (Set Int))
(declare-fun active@2 () (Array Int Bool))
(declare-fun active@2$dom () (Set Int))
(declare-fun active@3 () (Array Int Bool))
(declare-fun active@3$dom () (Set Int))
(declare-fun active@4 () (Array Int Bool))
(declare-fun active@4$dom () (Set Int))
(declare-fun color@1 () (Array Int String))
(declare-fun color@2 () (Array Int String))
(declare-fun color@2$dom () (Set Int))
(declare-fun color@3 () (Array Int String))
(declare-fun color@3$dom () (Set Int))
(declare-fun color@4 () (Array Int String))
(declare-fun color@4$dom () (Set Int))
(declare-fun tcolor@1 () String)
(declare-fun tcolor@2 () String)
(declare-fun tcolor@3 () String)
(declare-fun tcolor@4 () String)
(declare-fun tpos@2 () Int)
(declare-fun tpos@3 () Int)
(declare-fun tpos@4 () Int)
(assert (or (= active@1 active@2) (select active@1 0) (and (select active@1 0)
    (= active@1$dom active@2$dom) (= active@2 (store active@1 0 false)) (= color@1 color@2)
    (= tcolor@1 tcolor@2))))
(assert (or (and (= 0 tpos@2) (or (= "black" tcolor@2) (= "black" (select color@2 0)))
    (= 3 tpos@3) (= "white" tcolor@3) (= color@2$dom color@3$dom)
    (= color@3 (store color@2 0 "white")))
    (and (= tcolor@3 (ite (= "black" (select color@2 1)) "black" tcolor@2))
    (= active@2 active@3) (= color@3 (store color@2 1 "white"))) (and (= 2 tpos@2)
    (or (not (select active@2 2)) (= "black" (select color@2 2)) (= "black" tcolor@2))
    (= 1 tpos@3) (= tcolor@3 (ite (= "black" (select color@2 2)) "black" tcolor@2))
    (= active@2$dom active@3$dom) (= active@2 active@3) (= color@2$dom color@3$dom)
    (= color@3 (store color@2 2 "white"))) (and (= 3 tpos@2) (or (not (select active@2 3))
    (= "black" (select color@2 3)) (= "black" tcolor@2)) (= 2 tpos@3)
    (= tcolor@3 (ite (= "black" (select color@2 3)) "black" tcolor@2))
    (= active@2$dom active@3$dom) (= active@2 active@3) (= color@2$dom color@3$dom)
    (= color@3 (store color@2 3 "white"))) (and (select active@2 0)
    (or (and (= color@2$dom color@3$dom) (= color@3 (store color@2 0 "black")))
    (and (= active@2$dom active@3$dom) (= active@3 (store active@2 3 true))
    (= color@2$dom color@3$dom) (= color@3 (store color@2 0 "black")))) (= tpos@2 tpos@3)
    (= tcolor@2 tcolor@3)) (and (select active@2 0) (= active@3 (store active@2 0 false))
    (= color@2$dom color@3$dom) (= color@2 color@3) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3))
    (and (select active@2 1) (or (and (= active@2$dom active@3$dom)
    (= active@3 (store active@2 0 true)) (= color@2$dom color@3$dom)
    (= color@3 (store color@2 1 (select color@2 1)))) (and (= active@2$dom active@3$dom)
    (= active@3 (store active@2 2 true)) (= color@2$dom color@3$dom)
    (= color@3 (store color@2 1 "black")))) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3))
    (and (select active@2 1) (= active@2$dom active@3$dom) (= active@3 (store active@2 1 false))
    (= color@2$dom color@3$dom) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3))
    (and (select active@2 2) (or (and (= active@2$dom active@3$dom)
    (= active@3 (store active@2 0 true)) (= color@3 (store color@2 2 (select color@2 2))))
    (and (= color@2$dom color@3$dom) (= color@3 (store color@2 2 (select color@2 2))))
    (and (= color@2$dom color@3$dom) (= color@3 (store color@2 2 "black")))) (= tpos@2 tpos@3)
    (= tcolor@2 tcolor@3)) (and (select active@2 2) (= active@2$dom active@3$dom)
    (= active@3 (store active@2 2 false)) (= color@2$dom color@3$dom) (= color@2 color@3)
    (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 3)
    (or (and (= active@2$dom active@3$dom) (= active@3 (store active@2 0 true))
    (= color@2$dom color@3$dom) (= color@3 (store color@2 3 (select color@2 3))))
    (and (= active@2$dom active@3$dom) (= active@3 (store active@2 1 true))
    (= color@2$dom color@3$dom) (= color@3 (store color@2 3 (select color@2 3)))))
    (= tpos@2 tpos@3) (= tcolor@2 tcolor@3)) (and (select active@2 3)
    (= active@2$dom active@3$dom) (= active@3 (store active@2 3 false))
    (= color@2$dom color@3$dom) (= tpos@2 tpos@3) (= tcolor@2 tcolor@3))))
(assert (or (and (= 0 tpos@3) (or (= "black" tcolor@3) (= "black" (select color@3 0)))
    (= 3 tpos@4) (= "white" tcolor@4) (= active@3$dom active@4$dom) (= active@3 active@4)
    (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "white"))) (and (= 1 tpos@3)
    (or (not (select active@3 1)) (= "black" (select color@3 1)) (= "black" tcolor@3))
    (= 0 tpos@4) (= tcolor@4 (ite (= "black" (select color@3 1)) "black" tcolor@3))
    (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 1 "white"))) (and (= 2 tpos@3) (or (not (select active@3 2))
    (= "black" (select color@3 2)) (= "black" tcolor@3)) (= 1 tpos@4)
    (= tcolor@4 (ite (= "black" (select color@3 2)) "black" tcolor@3))
    (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 2 "white"))) (and (or (not (select active@3 3))
    (= "black" (select color@3 3)) (= "black" tcolor@3)) (= 2 tpos@4)
    (= tcolor@4 (ite (= "black" (select color@3 3)) "black" tcolor@3))
    (= active@3$dom active@4$dom) (= active@3 active@4) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 3 "white"))) (and (select active@3 0)
    (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 1 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black")))
    (and (= active@3$dom active@4$dom) (= active@4 (store active@3 2 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black")))
    (and (= active@3$dom active@4$dom) (= active@4 (store active@3 3 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 0 "black")))) (= tpos@3 tpos@4)
    (= tcolor@3 tcolor@4)) (and (select active@3 0) (= active@3$dom active@4$dom)
    (= active@4 (store active@3 0 false)) (= color@3$dom color@4$dom) (= color@3 color@4)
    (= tpos@3 tpos@4) (= tcolor@3 tcolor@4)) (and (select active@3 1)
    (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 0 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 1 (select color@3 1))))
    (and (= active@3$dom active@4$dom) (= active@4 (store active@3 2 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 1 "black")))
    (and (= active@3$dom active@4$dom) (= active@4 (store active@3 3 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 1 "black")))) (= tpos@3 tpos@4)
    (= tcolor@3 tcolor@4)) (and (= color@3 color@4) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4))
    (and (select active@3 2) (or (and (= active@3$dom active@4$dom)
    (= active@4 (store active@3 0 true)) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 2 (select color@3 2)))) (and (= active@3$dom active@4$dom)
    (= active@4 (store active@3 1 true)) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 2 (select color@3 2)))) (and (= active@3$dom active@4$dom)
    (= active@4 (store active@3 3 true)) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 2 "black"))))) (and (select active@3 3)
    (or (and (= active@3$dom active@4$dom) (= active@4 (store active@3 1 true))
    (= color@3$dom color@4$dom) (= color@4 (store color@3 3 (select color@3 3))))
    (and (= active@4 (store active@3 2 true)) (= color@3$dom color@4$dom)
    (= color@4 (store color@3 3 (select color@3 3))))) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4))
    (and (select active@3 3) (= active@4 (store active@3 3 false)) (= color@3$dom color@4$dom)
    (= color@3 color@4) (= tpos@3 tpos@4) (= tcolor@3 tcolor@4))))
(check-sat)
"#;

#[test]
fn the_token_rings_deadlock_query_settles_within_the_budget() {
    assert_eq!(run(TOKEN_RING_DEADLOCK), ["sat"]);
}

/// Forty distinct integers, then `x2 = x3`: a genuine `unsat` answered
/// `unknown`.  The candidate read `x1` and `x2` at one value under a
/// committed `x1 ≠ x2`.  The plain search orders such a pair in the same
/// descent (the trichotomy is unit once the equality is false); under the
/// arm the strict atoms were parked while the equality was unassigned and
/// their deferral memoised for the epoch, which the equality's assignment
/// did not change.  The collision gate now keeps them before it blocks, and
/// the next search decides them.
#[test]
fn the_strict_atoms_of_a_collided_disequality_are_decided() {
    let mut script = String::from("(set-logic QF_LIA)\n");
    for i in 1..=40 {
        script.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    script.push_str(&format!(
        "(assert (distinct {}))\n(check-sat)\n(assert (= x2 x3))\n(check-sat)\n",
        (1..=40)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(" ")
    ));
    assert_eq!(run(&script), ["sat", "unsat"]);
}

/// `(distinct a b)` over `(_ BitVec 1)`-indexed arrays in `(get-value)`:
/// the model distinguishes the two only at an index neither names (`a` the
/// constant `#b00`, `b` that constant with `#b0 ↦ #b00` written over
/// `#b01`), and the printed-model reading stopped open: over an infinite
/// index sort a differing default is an index neither names, and only that
/// case was read.  A small finite index sort is enumerated now.
#[test]
fn arrays_apart_at_an_unnamed_index_of_a_finite_sort_read_distinct() {
    let out = run("(set-logic QF_AUFBV)
        (declare-fun fa ((Array (_ BitVec 1) (_ BitVec 2))) (_ BitVec 2))
        (declare-const a (Array (_ BitVec 1) (_ BitVec 2)))
        (declare-const b (Array (_ BitVec 1) (_ BitVec 2)))
        (assert (distinct (fa a) (fa b)))
        (check-sat) (get-value ((distinct a b) (distinct (fa a) (fa b))))
        (push 1) (assert (= a b)) (check-sat) (pop 1) (check-sat)");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(out[1].matches("true").count(), 2, "{out:?}");
    assert_eq!(out[2], "unsat", "{out:?}");
    assert_eq!(out[3], "sat", "{out:?}");
}

/// Boolean indices under the arm: every form over `p`, `q` as the index of
/// one read, against every other, with the two reads equal or apart – the
/// exhaustive two-element models.  The kept compound arguments are what
/// decide it.
#[test]
fn boolean_index_forms_match_the_exhaustive_two_element_models() {
    let forms = [
        "p",
        "q",
        "(not p)",
        "(and p q)",
        "(or p q)",
        "(xor p q)",
        "(= p q)",
        "false",
    ];
    let eval = |form: usize, p: bool, q: bool| match form {
        0 => p,
        1 => q,
        2 => !p,
        3 => p && q,
        4 => p || q,
        5 => p != q,
        6 => p == q,
        _ => false,
    };
    for mode in ["eager", "lazy"] {
        for a in 0..forms.len() {
            for b in 0..forms.len() {
                for distinct in [false, true] {
                    let possible = [false, true].into_iter().any(|p| {
                        [false, true]
                            .into_iter()
                            .any(|q| !distinct || eval(a, p, q) != eval(b, p, q))
                    });
                    let value = u8::from(distinct);
                    let script = format!(
                        "(set-logic ALL)(set-option :theory-mode {mode})
                        (declare-const p Bool)(declare-const q Bool)(declare-const arr (Array Bool Int))
                        (assert (= (select arr {}) 0))(assert (= (select arr {}) {value}))(check-sat)",
                        forms[a], forms[b]
                    );
                    let expected = if possible { "sat" } else { "unsat" };
                    assert_eq!(run(&script), [expected], "{script}");
                }
            }
        }
    }
}

/// `0 ≤ x ≤ 12` with a read at `x` and at each `k`: thirteen congruence
/// refutations of `x = k`, and the arithmetic solver's infeasibility
/// detection closes once each refuted equality's strict disjunct is
/// decided.
#[test]
fn numeric_array_arrangements_close_over_a_thirteen_point_interval() {
    for quantified in [false, true] {
        let mut script = String::from(
            "(set-logic ALL)(declare-datatype E ((ea)(eb)))
            (declare-const x Int)(declare-const a (Array Int (Array Int E)))
            (assert (<= 0 x 12))(assert (= (select (select a x) 0) eb))",
        );
        if quantified {
            script.push_str("(assert (forall ((k Int)) (=> (and (<= 0 k) (<= k 12)) (= (select (select a k) 0) ea))))");
        } else {
            for k in 0..=12 {
                script.push_str(&format!("(assert (= (select (select a {k}) 0) ea))"));
            }
        }
        script.push_str("(check-sat)");
        assert_eq!(run(&script), ["unsat"], "{script}");
    }
}

/// A watch moved onto a parked literal makes it relevant again.  The
/// quasigroup cell's unit axiom ends in `(or (= e0 unit) … (= e5 unit))`;
/// three of its disjuncts were decided false mid-descent, the clause's
/// watches moved onto two of the three left, and those stayed parked – the
/// deferral's memo was dated by the search epoch alone, which an
/// assignment does not change.  The model gave `unit` a value of its own
/// and the printed-model net read the disjunction false: `unknown` for z3's
/// `sat`.  The memo is dated by the watches placed on a variable's lists
/// since (`nixie_sat`'s `TouchTable`).  The corpus file is external: the
/// test is skipped where it is absent.
#[test]
fn a_watch_moved_onto_a_parked_literal_decides_it() {
    for (cell, expected) in [
        ("QG-classification/loops6/iso_brn056.smt2", "sat"),
        ("QG-classification/loops6/iso_icl050.smt2", "unsat"),
    ] {
        let Some(script) =
            nixie_testcorpus::read_opt(&format!("smt-lib/non-incremental/QF_UF/{cell}"))
        else {
            continue;
        };
        assert_eq!(run(&script), [expected], "{cell}");
    }
}

/// `(distinct (h (select a x)) (h (select a y)))`: the two results are kept
/// apart, so the two rows must differ, and the rows differ only if the
/// search decides `x` against `y`.  Under the arm nothing needed
/// `(= (select a x) (select a y))` – congruence lives in the e-graph, not
/// in a clause – so it stayed unassigned and the model builder gave both
/// rows one value, two spellings of the constant array read equal by the
/// printed-model net: `unknown` for a `sat`.  A committed `f(A) ≠ f(B)`
/// now asks for the arrangement of every pair of its arguments the search
/// has not decided.
#[test]
fn arguments_of_distinguished_applications_are_arranged() {
    let out = run("(set-logic ALL)
        (declare-datatype E ((ea) (eb) (ec)))
        (declare-const x Int) (declare-const y Int)
        (assert (<= 0 x 4)) (assert (<= 0 y 4))
        (declare-fun h ((Array Int E)) Int)
        (declare-const a (Array Int (Array Int E)))
        (assert (distinct (h (select a x)) (h (select a y))))
        (assert (= (select (select a x) 0) ea))
        (check-sat)
        (get-value ((distinct (h (select a x)) (h (select a y)))))
        (push 1) (assert (= x y)) (check-sat) (pop 1) (check-sat)");
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(out[1].ends_with("true))"), "{out:?}");
    assert_eq!(out[2], "unsat", "{out:?}");
    assert_eq!(out[3], "sat", "{out:?}");
}
