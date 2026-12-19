//! The cone of influence of the state invariants (issue #157): the sweep
//! searches the specification reduced to what they can observe, and the
//! specification has the last word.
//!
//! Sixteen independent counters with an invariant that reads one of them
//! cost 251 G instructions where the same spec with the other fifteen
//! variables deleted by hand cost 78 M. A variable the invariants do not
//! read, and that nothing in their cone reads in `Init` or `Next`, cannot
//! change the verdict; the sweep leaves it out. What the slice cannot
//! promise – that its behaviours are the specification's – is why a `Sat`
//! of the slice is put to the specification before it is reported, and why
//! the deadlock search and the length question never read the slice.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, Verification};

const COUNTERS: &str = "---- MODULE C4 ----\nEXTENDS Integers\nVARIABLES x0, x1, x2, x3\nInit == x0 = 0 /\\ x1 = 0 /\\ x2 = 0 /\\ x3 = 0\nNext == (x0' = x0 + 1 /\\ x1' = x1 /\\ x2' = x2 /\\ x3' = x3)\n    \\/ (x0' = x0 /\\ x1' = x1 + 1 /\\ x2' = x2 /\\ x3' = x3)\n    \\/ (x0' = x0 /\\ x1' = x1 /\\ x2' = x2 + 1 /\\ x3' = x3)\n    \\/ (x0' = x0 /\\ x1' = x1 /\\ x2' = x2 /\\ x3' = x3 + 1)\nInv0 == x0 >= 0\nBad == x0 < 3\nLate == x0 <= 10\nAll == x0 >= 0 /\\ x1 >= 0 /\\ x2 >= 0 /\\ x3 >= 0\n====\n";

/// A counter `x` that may grow only while a clock `c` is under its bound.
/// The clock says nothing about `x` directly: in the slice, `x` may grow at
/// every step; in the specification, it may not.
const CLOCKED: &str = "---- MODULE Clocked ----\nEXTENDS Integers\nVARIABLES x, c\nInit == x = 0 /\\ c = 0\nNext == (x' = x + 1 /\\ c' = c + 1 /\\ c < 2)\n    \\/ (x' = x /\\ c' = c + 1 /\\ c < 5)\nBound == x <= 2\nInv == x >= 0\n====\n";

fn prepared(src: &str, inv: &str, tm: &mut TermManager) -> Bmc {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    Bmc::prepare(&spec, module, "Init", "Next", inv, &[], tm).expect("prepares")
}

/// The three counters the invariant does not read are left out of the
/// sweep; the sweep is still the specification's.
#[test]
fn the_variables_outside_the_cone_are_left_out() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(COUNTERS, "Late", &mut tm);
    let slice = bmc.slice().expect("three of four counters are outside");
    assert_eq!(slice.dropped, vec!["x1", "x2", "x3"]);
    assert_eq!(slice.kept, vec!["x0"]);
    assert_eq!(
        slice.init,
        nixie_tla::kera::Kera::Eq(
            nixie_tla::kera::Kera::Var(nixie_tla::Name::from("x0")).rc(),
            nixie_tla::kera::Kera::Int("0".into()).rc()
        )
        .rc()
    );
    // `x0' = x0 + 1 \/ x0' = x0`: three disjuncts became one.
    let nixie_tla::kera::Kera::Or(xs) = slice.next.as_ref() else {
        panic!("the projected action is a disjunction");
    };
    assert_eq!(xs.len(), 2);
    let out = bmc.check(5, &mut tm).expect("checks");
    assert_eq!(out, Outcome::NoViolationWithin(5), "{out:?}");
    assert_eq!(bmc.verification(), None, "no candidate in five steps");
}

/// An invariant that reads everything gets the whole specification, and so
/// does a second one read beside the first.
#[test]
fn an_invariant_that_reads_everything_is_not_sliced() {
    let mut tm = TermManager::new();
    let bmc = prepared(COUNTERS, "All", &mut tm);
    assert!(bmc.slice().is_none());
    // And a second invariant read beside the first widens the cone to both.
    let src = "---- MODULE Two ----\nEXTENDS Integers\nVARIABLES x, y, z\nInit == x = 0 /\\ y = 0 /\\ z = 0\nNext == (x' = x + 1 /\\ y' = y /\\ z' = z) \\/ (x' = x /\\ y' = y + 1 /\\ z' = z)\nInv0 == x >= 0\nInv1 == y >= 0\n====\n";
    let bmc = prepared(src, "Inv0", &mut tm);
    assert_eq!(
        bmc.slice().map(|s| s.dropped.clone()),
        Some(vec!["y".to_string(), "z".to_string()])
    );
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut bmc = Bmc::prepare_with_config(
        &spec,
        module,
        nixie_tla_check::bmc::Roles {
            init: "Init",
            next: "Next",
            inv: &["Inv0", "Inv1"],
            constraints: &[],
        },
        &nixie_tla_syntax::TlcConfig::default(),
        &mut tm,
    )
    .expect("prepares both");
    assert_eq!(
        bmc.slice().map(|s| s.dropped.clone()),
        Some(vec!["z".to_string()])
    );
    let out = bmc.check(4, &mut tm).expect("checks");
    assert_eq!(out, Outcome::NoViolationWithin(4), "{out:?}");
}

/// A real violation is found at its step, confirmed against the
/// specification, and the trace carries every variable at every step.
#[test]
fn a_violation_is_found_at_its_step_with_every_variable_in_the_trace() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(COUNTERS, "Bad", &mut tm);
    assert!(bmc.slice().is_some());
    let out = bmc.check(6, &mut tm).expect("checks");
    assert_eq!(out, Outcome::Violation { step: 3 }, "{out:?}");
    assert_eq!(bmc.verification(), Some(&Verification::Replayed));
    let trace = bmc.counterexample().expect("a trace");
    assert_eq!(trace.states.len(), 4);
    for (k, state) in trace.states.iter().enumerate() {
        assert_eq!(
            state.get(&nixie_tla::Name::from("x0")),
            Some(&nixie_tla::Value::Int(k as i128))
        );
        for left_out in ["x1", "x2", "x3"] {
            assert!(
                state.contains_key(&nixie_tla::Name::from(left_out)),
                "state {k} prints {left_out}"
            );
        }
    }
}

/// A candidate the slice invents – the counter growing past where the
/// specification's clock lets it – is put to the specification and refuted
/// there. The sweep then starts over on the specification: the bound's
/// answer is the same as without a slice, no trace is behind it, the slice
/// is dropped, and the deadlock the clock causes is still found.
#[test]
fn a_candidate_the_slice_invents_is_refuted_by_the_specification() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(CLOCKED, "Bound", &mut tm);
    let slice = bmc.slice().expect("the clock is outside the cone of x");
    assert_eq!(slice.dropped, vec!["c"]);
    for depth in [3u32, 4, 5] {
        let out = bmc.check(depth, &mut tm).expect("checks");
        assert_eq!(
            out,
            Outcome::NoViolationWithin(depth),
            "depth {depth}: {out:?}"
        );
        assert_eq!(bmc.verification(), None, "depth {depth}");
        assert!(bmc.counterexample().is_none(), "depth {depth}");
    }
    assert!(bmc.slice().is_none(), "the slice is dropped");
    let out = bmc.check(6, &mut tm).expect("checks");
    assert_eq!(out, Outcome::Deadlock { step: 5 }, "{out:?}");
}

/// The sweep that replaces a refuted slice is the specification's own,
/// depth by depth: a violation beyond where the slice ran ahead is found
/// at its step.
#[test]
fn the_sweep_that_replaces_the_slice_still_finds_a_violation() {
    // The clock lets the counter grow twice, stops it until it reads 5,
    // and lets it grow again: `Bound` is broken at the sixth step, where
    // the slice – the counter free to grow every step – had "broken" it
    // at the third.
    let src = "---- MODULE Later ----\nEXTENDS Integers\nVARIABLES x, c\nInit == x = 0 /\\ c = 0\nNext == (x' = x + 1 /\\ c' = c + 1 /\\ c < 2)\n    \\/ (x' = x /\\ c' = c + 1 /\\ c < 9)\n    \\/ (x' = x + 1 /\\ c >= 5 /\\ c < 9)\nBound == x <= 2\n====\n";
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, "Bound", &mut tm);
    assert_eq!(
        bmc.slice().map(|s| s.dropped.clone()),
        Some(vec!["c".to_string()])
    );
    let out = bmc.check(7, &mut tm).expect("checks");
    assert_eq!(out, Outcome::Violation { step: 6 }, "{out:?}");
    assert_eq!(bmc.verification(), Some(&Verification::Replayed));
    assert!(bmc.slice().is_none());
}

/// The same specification without its clock has the violation the slice
/// finds: the confirmation is what tells the two apart.
#[test]
fn the_same_shape_without_the_clock_is_violated_where_the_slice_says() {
    let src = "---- MODULE Free ----\nEXTENDS Integers\nVARIABLES x, c\nInit == x = 0 /\\ c = 0\nNext == (x' = x + 1 /\\ c' = c + 1 /\\ c >= 0)\n    \\/ (x' = x /\\ c' = c + 1 /\\ c < 5)\nBound == x <= 2\n====\n";
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, "Bound", &mut tm);
    assert_eq!(
        bmc.slice().map(|s| s.dropped.clone()),
        Some(vec!["c".to_string()])
    );
    let out = bmc.check(6, &mut tm).expect("checks");
    assert_eq!(out, Outcome::Violation { step: 3 }, "{out:?}");
    assert_eq!(bmc.verification(), Some(&Verification::Replayed));
}

/// A deadlock caused by the variable the sweep left out is still found: the
/// deadlock search reads the specification.
#[test]
fn a_deadlock_of_the_variable_left_out_is_found() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(CLOCKED, "Inv", &mut tm);
    assert!(bmc.slice().is_some());
    let out = bmc.check(6, &mut tm).expect("checks");
    assert_eq!(out, Outcome::Deadlock { step: 5 }, "{out:?}");
    assert_eq!(
        bmc.induction_proof(),
        Some(1),
        "the sweep was proved, the deadlock still found"
    );
}

/// So is the length question: the slice's behaviours run on past where the
/// specification stops, and `ExecutionsTooShort` is the specification's.
#[test]
fn the_length_question_is_the_specifications() {
    let mut tm = TermManager::new();
    let mut bmc = prepared(CLOCKED, "Inv", &mut tm);
    bmc.set_check_deadlocks(false);
    let out = bmc.check(8, &mut tm).expect("checks");
    assert_eq!(out, Outcome::ExecutionsTooShort, "{out:?}");
}

/// An action invariant is a property of a step pair, and a trace invariant
/// of the history: neither is sliced.
#[test]
fn an_action_or_trace_invariant_is_not_sliced() {
    // The trace-invariant shape of `tests/trace_invariants.rs`: a sequence
    // of records over annotated state variables.
    let action = "---- MODULE A ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = x + 1 /\\ y' = y\nStepInv == x' > x\n====\n";
    let trace = r#"---------------------------- MODULE T --------------------------------
EXTENDS Integers, Sequences, FiniteSets
VARIABLES
    \* @typeAlias: set = Set(Int);
    \* @typeAlias: state = { In: $set, Done: $set, Out: $set };
    \* @type: $set;
    In,
    \* @type: $set;
    Done,
    \* @type: $set;
    Out
Init == In = {} /\ Done = {} /\ Out = {}
Next == UNCHANGED <<In, Done, Out>>
\* @type: Seq($state) => Bool;
AlwaysTrue(hist) == TRUE
===============================================================================
"#;
    let mut tm = TermManager::new();
    let bmc = prepared(action, "StepInv", &mut tm);
    assert!(bmc.slice().is_none(), "an action invariant");
    let bmc = prepared(trace, "AlwaysTrue", &mut tm);
    assert!(bmc.slice().is_none(), "a trace invariant");
}

/// A witness a kept assignment reads keeps its own constraints: `\E k \in
/// Nat : k <= 2 /\ x' = x + k` is skolemized to a witness per step, and the
/// witness's two constraints stay with `x' = x + k`, `y` gone.
#[test]
fn a_witness_keeps_its_constraints() {
    let src = "---- MODULE E ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == \\E k \\in Nat : k <= 2 /\\ x' = x + k /\\ y' = y\nLate == x <= 10\n====\n";
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, "Late", &mut tm);
    let slice = bmc.slice().expect("y is outside");
    assert_eq!(slice.dropped, vec!["y"]);
    let witnesses: Vec<&String> = slice
        .kept
        .iter()
        .filter(|n| nixie_tla::lower::is_skolem_witness(n))
        .collect();
    assert_eq!(witnesses.len(), 1, "{:?}", slice.kept);
    let nixie_tla::kera::Kera::And(xs) = slice.next.as_ref() else {
        panic!("a conjunction: {:?}", slice.next);
    };
    assert_eq!(xs.len(), 2, "{:?}", slice.next);
    // The witness's bound stays with its assignment.
    assert!(
        format!("{:?}", slice.next).contains("Cmp(Le"),
        "{:?}",
        slice.next
    );
    assert!(
        !format!("{:?}", slice.next).contains("\"y\""),
        "{:?}",
        slice.next
    );
    let nixie_tla::kera::Kera::In(w, _) = xs[0].as_ref() else {
        panic!("the witness's membership comes first: {:?}", slice.next);
    };
    let nixie_tla::kera::Kera::Var(n) = w.as_ref() else {
        panic!("the membership is of a name: {:?}", slice.next);
    };
    assert!(
        nixie_tla::lower::is_skolem_witness(n.as_str()),
        "{:?}",
        slice.next
    );
    let out = bmc.check(5, &mut tm).expect("checks");
    assert_eq!(out, Outcome::NoViolationWithin(5), "{out:?}");
}

/// A `--max-error` search reads its later traces from the specification:
/// the clause that rules the first one out speaks about every variable at
/// every step, and the second search is the specification's own.
#[test]
fn a_max_error_search_reads_its_later_traces_from_the_specification() {
    let src = "---- MODULE Twice ----\nEXTENDS Integers\nVARIABLES x, c\nInit == x = 0 /\\ c \\in {0, 1}\nNext == x' = x + 1 /\\ c' = c\nBad == x < 3\n====\n";
    let mut tm = TermManager::new();
    let mut bmc = prepared(src, "Bad", &mut tm);
    assert_eq!(
        bmc.slice().map(|s| s.dropped.clone()),
        Some(vec!["c".to_string()])
    );
    let first = bmc.check(4, &mut tm).expect("checks");
    assert_eq!(first, Outcome::Violation { step: 3 }, "{first:?}");
    let c_first = bmc.counterexample().expect("a trace").states[0]
        .get(&nixie_tla::Name::from("c"))
        .cloned();
    assert!(
        bmc.block_counterexample(&mut tm),
        "the trace is a constraint"
    );
    // `c` has two initial values and nothing else differs: the second
    // trace is the other one.
    let second = bmc.check(4, &mut tm).expect("checks again");
    assert_eq!(second, Outcome::Violation { step: 3 }, "{second:?}");
    let c_second = bmc.counterexample().expect("a trace").states[0]
        .get(&nixie_tla::Name::from("c"))
        .cloned();
    assert_ne!(c_first, c_second, "the traces differ where the block looks");
    assert!(bmc.block_counterexample(&mut tm));
    let third = bmc.check(4, &mut tm).expect("checks a third time");
    assert_eq!(third, Outcome::NoViolationWithin(4), "{third:?}");
}
