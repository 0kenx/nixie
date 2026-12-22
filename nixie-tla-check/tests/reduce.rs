//! Ample-set reduction (`--reduce`): what it preserves, when it turns off,
//! and the audit that checks what each reduction rests on.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// Lower `src` under `cfg` for the explicit engine, and run `body` on what
/// it lowered: the terms borrow what they were lowered from, so both are
/// kept in one frame.
fn with_spec<R>(src: &str, cfg: &str, body: impl FnOnce(&explicit::Spec) -> R) -> R {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = nixie_tla_syntax::safety_form_under(
        &spec,
        module,
        &nixie_tla_syntax::check_spec(&spec),
        name,
        &constant,
    )
    .expect("decomposes");
    let roles = SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: &[],
        constraints: &[],
        subscript: None,
    };
    let prepared = explicit::Spec::prepare(
        &spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    body(&prepared)
}

/// The options of a run: the configuration's deadlock setting, and whether
/// to reduce (and audit the reduction).
fn options(cfg: &str, reduce: bool, audit: bool) -> Options {
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        reduce,
        audit,
        ..Options::default()
    }
}

fn check(spec: &explicit::Spec, opts: &Options) -> (Verdict, Stats) {
    let mut stats = Stats::default();
    (explicit::check(spec, opts, &mut stats), stats)
}

/// What a verdict says, without its trace.
fn kind(v: &Verdict) -> String {
    match v {
        Verdict::NoError { proved } => format!("NoError {proved:?}"),
        Verdict::Invariant { name, .. } => format!("Invariant {name}"),
        Verdict::ActionInvariant { name, .. } => format!("ActionInvariant {name}"),
        Verdict::Deadlock { .. } => "Deadlock".to_string(),
        Verdict::Safety { name, step, .. } => format!("Safety {name} step {step}"),
        Verdict::Property { name, .. } => format!("Property {name}"),
        Verdict::Unknown(why) => format!("Unknown {why}"),
    }
}

/// The same specification three ways: unreduced, reduced, reduced and
/// audited. The three verdicts agree, and the two reduced runs explore the
/// same states.
struct Runs {
    whole: (Verdict, Stats),
    reduced: (Verdict, Stats),
    audited: (Verdict, Stats),
}

fn agree(src: &str, cfg: &str) -> Runs {
    with_spec(src, cfg, |spec| {
        let whole = check(spec, &options(cfg, false, false));
        let reduced = check(spec, &options(cfg, true, false));
        let audited = check(spec, &options(cfg, true, true));
        assert_eq!(kind(&whole.0), kind(&reduced.0), "reduced: {:?}", reduced.0);
        assert_eq!(kind(&whole.0), kind(&audited.0), "audited: {:?}", audited.0);
        assert_eq!(reduced.1.states, audited.1.states);
        Runs {
            whole,
            reduced,
            audited,
        }
    })
}

/// Two processes with nothing in common: `x` toggles, `z` counts to 2, and
/// only `z = 2` breaks the invariant.
const CYCLE: &str = r#"
---- MODULE Cycle ----
VARIABLE x, z
Init == x = 0 /\ z = 0
P == \/ (x = 0 /\ x' = 1 /\ z' = z)
    \/ (x = 1 /\ x' = 0 /\ z' = z)
Q == \/ (z = 0 /\ z' = 2 /\ x' = x)
    \/ (z = 0 /\ z' = 1 /\ x' = x)
    \/ (z = 1 /\ z' = 0 /\ x' = x)
Next == P \/ Q
Inv == z # 2
Spec == Init /\ [][Next]_<<x, z>>
====
"#;

#[test]
fn the_cycle_condition_finds_what_the_optimistic_search_leaves() {
    // From `(0, 0)`, `P` is expanded through its first action alone and so
    // is `(1, 0)`: the ample successors are new, and the cycle `(0, 0) ->
    // (1, 0) -> (0, 0)` closes with `Q` never taken. The finished graph
    // shows it, `(1, 0)` is forced whole, and the replay finds `z = 2`.
    let r = agree(CYCLE, "SPECIFICATION Spec\nINVARIANT Inv\n");
    let (reduced, audited) = (&r.reduced.1, &r.audited.1);
    assert!(
        matches!(r.whole.0, Verdict::Invariant { .. }),
        "{:?}",
        r.whole.0
    );
    assert!(reduced.replays >= 2, "one replay at least: {reduced:?}");
    assert_eq!(reduced.states, 3, "(0, 0), (1, 0) and the violating (1, 2)");
    assert!(audited.reduced >= 1);
}

const STAIR: &str = r#"
---- MODULE Stair ----
VARIABLE c, phase
p1 == 1
p2 == 2
p3 == 3
p4 == 4
Procs == {p1, p2, p3, p4}
Init == c = [p \in Procs |-> 0] /\ phase = 0
Next == \/ \E self \in Procs : (c[self] < 3 /\ c' = [c EXCEPT ![self] = c[self] + 1] /\ phase' = phase)
        \/ (phase = 0 /\ phase' = 1 /\ c' = c)
Spec == Init /\ [][Next]_<<c, phase>>
NeverDown == c' >= c
Eventually == <>[](phase = 1)
PhaseOK == phase <= 1
LocalOK == \A p \in Procs : c[p] <= 3
NotAll == ~(\A p \in Procs : c[p] = 3)
====
"#;

#[test]
fn actions_invisible_to_the_invariant_are_reduced() {
    // Under an invariant that reads `phase` alone, the local steps are
    // invisible: the search takes one process to its end before the next,
    // and the interleavings inside a staircase are never states of it.
    let r = agree(
        STAIR,
        "SPECIFICATION Spec\nINVARIANT PhaseOK\nCHECK_DEADLOCK FALSE\n",
    );
    let (whole, reduced, audited) = (&r.whole.1, &r.reduced.1, &r.audited.1);
    assert!(
        matches!(r.whole.0, Verdict::NoError { .. }),
        "{:?}",
        r.whole.0
    );
    assert_eq!(whole.states, 512, "(3 + 1)^4 cells times 2 phases");
    assert!(
        reduced.states * 4 < whole.states,
        "a staircase, not the product: {} for {}",
        reduced.states,
        whole.states
    );
    assert!(
        reduced.reduced > 0 && reduced.actions == 5 && reduced.leaves == 2,
        "{reduced:?}"
    );
    assert!(reduced.not_reduced.is_none(), "{reduced:?}");
    assert_eq!(audited.states, reduced.states);
}

#[test]
fn a_deadlock_at_the_end_of_the_staircase_is_found_under_reduction() {
    let r = agree(STAIR, "SPECIFICATION Spec\nINVARIANT PhaseOK\n");
    assert!(
        matches!(r.whole.0, Verdict::Deadlock { .. }),
        "{:?}",
        r.whole.0
    );
    assert!(
        matches!(r.reduced.0, Verdict::Deadlock { .. }),
        "{:?}",
        r.reduced.0
    );
    assert!(r.reduced.1.states < r.whole.1.states);
}

#[test]
fn an_invariant_reading_what_every_action_writes_leaves_nothing_to_reduce() {
    // `LocalOK` reads every cell the actions write: no action is invisible
    // to it, and the run says why it searched whole.
    let r = agree(STAIR, "SPECIFICATION Spec\nINVARIANT LocalOK PhaseOK\n");
    let (whole, reduced) = (&r.whole.1, &r.reduced.1);
    assert_eq!(reduced.states, whole.states);
    let why = reduced.not_reduced.as_deref().unwrap_or_default();
    assert!(why.contains("invisible"), "{why}");
}

#[test]
fn a_violation_that_commuting_would_hide_is_found() {
    // `x` goes 0 → 1 and never back; `z` goes 0 → 2. The violating state
    // `(0, 2)` is reached only before `x` moves: had the step of `x` been
    // an ample set at `(0, 0)`, `z = 2` would have been commuted to
    // `(1, 2)`, which satisfies the invariant. The step of `x` writes what
    // the invariant reads, so it is never in a proper ample set.
    let src = r#"
---- MODULE Hide ----
VARIABLE x, z
Init == x = 0 /\ z = 0
Next == \/ (x = 0 /\ x' = 1 /\ z' = z)
        \/ (z = 0 /\ z' = 2 /\ x' = x)
Spec == Init /\ [][Next]_<<x, z>>
Inv == ~(x = 0 /\ z = 2)
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nINVARIANT Inv\n");
    assert!(
        matches!(r.whole.0, Verdict::Invariant { .. }),
        "{:?}",
        r.whole.0
    );
    // Both steps write what the invariant reads: nothing is reduced, and
    // the violation is found at the same state.
    assert_eq!(r.reduced.1.states, r.whole.1.states, "{:?}", r.reduced.1);
    assert!(r.reduced.1.not_reduced.is_some());
}

#[test]
fn an_invariant_over_the_reduced_actions_leaves_the_search_whole() {
    // `NotAll` reads the cells, so nothing is invisible: the reduced search
    // is the whole one. The violation is found either way.
    let r = agree(STAIR, "SPECIFICATION Spec\nINVARIANT NotAll PhaseOK\n");
    assert!(
        matches!(r.whole.0, Verdict::Invariant { .. }),
        "{:?}",
        r.whole.0
    );
    assert_eq!(r.reduced.1.states, r.whole.1.states);
}

#[test]
fn an_action_invariant_turns_the_reduction_off() {
    let r = agree(
        STAIR,
        "SPECIFICATION Spec\nINVARIANT PhaseOK\nINVARIANT NeverDown\n",
    );
    let (whole, reduced) = (&r.whole.1, &r.reduced.1);
    assert!(reduced.not_reduced.is_some(), "{reduced:?}");
    assert_eq!(reduced.states, whole.states);
}

#[test]
fn a_temporal_property_turns_the_reduction_off() {
    let r = agree(
        STAIR,
        "SPECIFICATION Spec\nINVARIANT PhaseOK\nPROPERTY Eventually\n",
    );
    let (whole, reduced) = (&r.whole.1, &r.reduced.1);
    assert!(reduced.not_reduced.is_some(), "{reduced:?}");
    assert_eq!(reduced.states, whole.states);
}

#[test]
fn a_table_with_no_independent_pair_says_so_and_changes_nothing() {
    // One variable, two steps of one process: nothing to commute, and the
    // invariant reads the variable anyway.
    let src = r#"
---- MODULE Solo ----
VARIABLE x
Init == x = 0
Next == \/ (x < 3 /\ x' = x + 1)
        \/ (x = 3 /\ x' = 0)
Spec == Init /\ [][Next]_x
Inv == x <= 3
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nINVARIANT Inv\n");
    assert_eq!(r.reduced.1.states, r.whole.1.states);
    let why = r.reduced.1.not_reduced.as_deref().unwrap_or_default();
    assert!(why.contains("invisible"), "{why}");
}

#[test]
fn a_next_that_is_one_action_says_so() {
    // A binder over an empty state variable: no frame, not crossed, and
    // `Next` stays one action.
    let src = r#"
---- MODULE One ----
VARIABLE x
Init == x = {}
Next == \E m \in x : x' = x \cup {m + 1}
Spec == Init /\ [][Next]_x
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_eq!(r.reduced.1.states, r.whole.1.states);
    let why = r.reduced.1.not_reduced.as_deref().unwrap_or_default();
    assert!(why.contains("one action"), "{why}");
}

/// A binder over a set-valued state variable: instantiated over the
/// variable's frame, with the membership kept as a guard.
const ACTIVE: &str = r#"
---- MODULE Active ----
VARIABLE active, pc
p1 == 1
p2 == 2
p3 == 3
Procs == {p1, p2, p3}
Init == active = Procs /\ pc = [p \in Procs |-> 0]
Drop(self) == active' = active \ {self} /\ pc' = pc
Next == \E self \in active :
        \/ (pc[self] < 2 /\ pc' = [pc EXCEPT ![self] = pc[self] + 1] /\ active' = active)
        \/ Drop(self)
Spec == Init /\ [][Next]_<<active, pc>>
Bounded == \A p \in Procs : pc[p] <= 2
===="#;

#[test]
fn a_binder_over_a_set_valued_variable_is_instantiated_over_its_frame() {
    // With no invariant: every action is invisible, and the drop of a
    // process is commuted past the steps of the others.
    let r = agree(ACTIVE, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    let (whole, reduced, audited) = (&r.whole.1, &r.reduced.1, &r.audited.1);
    assert!(
        matches!(r.whole.0, Verdict::NoError { .. }),
        "{:?}",
        r.whole.0
    );
    assert!(
        reduced.actions > 0,
        "the table crosses the binder: {reduced:?}"
    );
    assert!(
        reduced.states < whole.states,
        "{} vs {}",
        reduced.states,
        whole.states
    );
    assert!(audited.states == reduced.states);
}

#[test]
fn the_frame_guard_keeps_an_inactive_process_from_stepping() {
    // `p1` counts to 2 before it is dropped, and only then.
    let src = r#"
---- MODULE ActiveOnce ----
VARIABLE active, pc
p1 == 1
p2 == 2
Procs == {p1, p2}
Init == active = Procs /\ pc = [p \in Procs |-> 0]
Drop(self) == active' = active \ {self} /\ pc' = pc
Next == \E self \in active :
        \/ (pc[self] < 3 /\ pc' = [pc EXCEPT ![self] = pc[self] + 1] /\ active' = active)
        \/ Drop(self)
Spec == Init /\ [][Next]_<<active, pc>>
P1Dropped == pc[p1] <= 1
====
"#;
    with_spec(src, "SPECIFICATION Spec\nINVARIANT P1Dropped\n", |spec| {
        let (whole, _) = check(spec, &options("", false, false));
        let (reduced, reduced_stats) = check(spec, &options("", true, true));
        assert!(matches!(whole, Verdict::Invariant { .. }), "{whole:?}");
        assert_eq!(kind(&reduced), kind(&whole), "{reduced:?}");
        assert!(reduced_stats.states > 0);
    });
}

#[test]
fn a_set_valued_variable_whose_frame_grows_is_still_covered() {
    // `active` regains `p1` through a step: the frame closes under it.
    let src = r#"
---- MODULE Rejoin ----
VARIABLE active, pc
p1 == 1
p2 == 2
Procs == {p1, p2}
Init == active = {p2} /\ pc = [p \in Procs |-> 0]
Next == \/ (\E self \in active : pc[self] < 2 /\ pc' = [pc EXCEPT ![self] = pc[self] + 1] /\ active' = active)
        \/ (active' = active \cup {p1} /\ pc' = pc)
Spec == Init /\ [][Next]_<<active, pc>>
Bounded == \A p \in Procs : pc[p] <= 2
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nINVARIANT Bounded\n");
    let (whole, reduced) = (&r.whole.1, &r.reduced.1);
    assert!(
        matches!(r.whole.0, Verdict::NoError { .. }),
        "{:?}",
        r.whole.0
    );
    assert!(reduced.states <= whole.states);
}

// ======== the memo of the state invariants ========

/// Two independent variables of four values each.
const GRID: &str = r#"
---- MODULE Grid ----
VARIABLE a, b
Init == a = 0 /\ b = 0
Next == \/ (a < 3 /\ a' = a + 1 /\ b' = b)
        \/ (b < 3 /\ b' = b + 1 /\ a' = a)
        \/ (a' = a /\ b' = b)
Spec == Init /\ [][Next]_<<a, b>>
AOK == a <= 3
ABOK == a <= 3 /\ b <= 3
ABad == a # 2
====
"#;

#[test]
fn an_invariant_is_evaluated_once_per_projection_of_the_state() {
    // `AOK` reads `a` alone: its truth on the sixteen states takes four
    // evaluations, one per value of `a`, and the other twelve are kept.
    with_spec(GRID, "SPECIFICATION Spec\nINVARIANT AOK\n", |spec| {
        let (v, stats) = check(spec, &options("", false, false));
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(stats.states, 16);
        assert_eq!(stats.invariant_evaluations, 4, "{stats:?}");
        assert_eq!(stats.invariant_memo_hits, 12, "{stats:?}");
    });
}

#[test]
fn an_invariant_reading_every_variable_keeps_nothing() {
    with_spec(GRID, "SPECIFICATION Spec\nINVARIANT ABOK\n", |spec| {
        let (v, stats) = check(spec, &options("", false, false));
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(stats.invariant_evaluations, 16, "{stats:?}");
        assert_eq!(stats.invariant_memo_hits, 0, "{stats:?}");
    });
}

/// A set that loses its member, and a step that moves nothing else: the
/// states after it differ from the one before in `sent` alone.
const SUBSET: &str = r#"
---- MODULE Subset ----
VARIABLE sent, step
Init == sent = {1} /\ step = 0
Next == \/ step = 0 /\ sent' = {} /\ step' = 1
        \/ step = 1 /\ sent' = sent /\ step' = 2
Spec == Init /\ [][Next]_<<sent, step>>
OwedForm == \A t \in {1} : t \in sent
SubsetForm == {1} \subseteq sent
====
"#;

#[test]
fn a_subset_invariant_is_kept_by_the_set_it_is_a_subset_of() {
    // `\A t \in {1} : t \\in sent` and its subset spelling read `sent`, a
    // monotone read to an action's footprint: true of a set and of every
    // addition to it, false after a removal. The three states differ in
    // `step` alone besides `sent`, and a verdict kept without `sent` saw
    // the initial state's truth stand for the empty set's – `NoError` where
    // TLC reports the violation (the corpus's `\A t \\in died : t \\in told`).
    // With `sent` read: the initial state and the empty set are two
    // evaluations, and nothing is kept.
    for inv in ["OwedForm", "SubsetForm"] {
        with_spec(
            SUBSET,
            &format!("SPECIFICATION Spec\nINVARIANT {inv}\n"),
            |spec| {
                let (v, stats) = check(spec, &options("", false, false));
                let Verdict::Invariant { name, trace } = &v else {
                    panic!("{inv}: expected a violation, got {v:?}");
                };
                assert_eq!(name, inv);
                let last = trace.states.last().expect("a last state");
                assert_eq!(
                    last[&nixie_tla::Name::from("sent")],
                    nixie_tla::Value::Set(Default::default()),
                    "{trace}"
                );
                assert_eq!(stats.states, 2, "{inv}: {stats:?}");
                assert_eq!(stats.invariant_evaluations, 2, "{inv}: {stats:?}");
                assert_eq!(stats.invariant_memo_hits, 0, "{inv}: {stats:?}");
            },
        );
    }
}

#[test]
fn an_addition_to_the_set_an_invariant_is_a_subset_of_is_visible_to_the_reduction() {
    // `m \\subseteq sent`: the step that adds to `sent` reads as independent
    // of the step that fills `m`, and a monotone read conflicts with no
    // addition – but it turns the invariant's false into a true. Expanded
    // through the addition alone, the search reached `(m = {1}, sent =
    // {1})` and never `(m = {1}, sent = {})`, which violates it: the step
    // that writes what the invariant reads is visible, and never in a
    // proper ample set.
    let src = r#"
---- MODULE SubsetAdd ----
VARIABLE m, sent
Init == m = {} /\ sent = {}
Next == \/ sent' = sent \cup {1} /\ m' = m
        \/ m' = {1} /\ sent' = sent
Spec == Init /\ [][Next]_<<m, sent>>
Inv == m \subseteq sent
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nINVARIANT Inv\n");
    assert!(
        matches!(r.whole.0, Verdict::Invariant { .. }),
        "{:?}",
        r.whole.0
    );
    assert_eq!(r.reduced.1.states, r.whole.1.states, "{:?}", r.reduced.1);
    assert!(r.reduced.1.not_reduced.is_some(), "{:?}", r.reduced.1);
}

#[test]
fn a_violation_is_found_at_the_first_state_of_its_projection() {
    with_spec(GRID, "SPECIFICATION Spec\nINVARIANT ABad\n", |spec| {
        let (v, stats) = check(spec, &options("", false, false));
        match v {
            Verdict::Invariant { name, trace } => {
                assert_eq!(name, "ABad");
                let last = trace.states.last().expect("a last state");
                assert_eq!(
                    last[&nixie_tla::Name::from("a")],
                    nixie_tla::Value::Int(2),
                    "{trace}"
                );
            }
            other => panic!("{other:?}"),
        }
        // `(0, 0)`, `(1, 0)` and `(2, 0)` were evaluated; `(0, 1)` was a hit.
        assert_eq!(stats.invariant_evaluations, 3, "{stats:?}");
        assert_eq!(stats.invariant_memo_hits, 1, "{stats:?}");
    });
}

#[test]
fn enabled_is_read_by_the_variables_it_reads() {
    // `ENABLED` of the whole action reads both variables.
    let src = r#"
---- MODULE Grid ----
VARIABLE a, b
Init == a = 0 /\ b = 0
Next == \/ (a < 3 /\ a' = a + 1 /\ b' = b)
        \/ (b < 3 /\ b' = b + 1 /\ a' = a)
        \/ (a' = a /\ b' = b)
Spec == Init /\ [][Next]_<<a, b>>
Can == ENABLED (a' = a + 1 /\ b' = b)
====
"#;
    with_spec(src, "SPECIFICATION Spec\nINVARIANT Can\n", |spec| {
        let (v, stats) = check(spec, &options("", false, false));
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(stats.states, 16, "{stats:?}");
        // `a` alone decides it: four projections, four evaluations.
        assert_eq!(stats.invariant_evaluations, 4, "{stats:?}");
    });
}

/// Two leaves without a binder, so each is a group of its own: `P` counts
/// `x` to 2 and has a step that returns to the state, `Q` sets `y` once.
const AGAIN: &str = r#"
---- MODULE Again ----
VARIABLE x, y
Init == x = 0 /\ y = 0
P == \/ (x < 2 /\ x' = x + 1 /\ y' = y)
    \/ (x' = x /\ y' = y)
Q == \/ (y # 1 /\ y' = 1 /\ x' = x)
    \/ (y' = y /\ x' = x)
Next == P \/ Q
Spec == Init /\ [][Next]_<<x, y>>
====
"#;

#[test]
fn a_step_that_returns_to_the_state_leaves_the_ample_set() {
    // Every state enables a step whose successor is the state. Kept in the
    // ample set, it is a self-loop, a cycle with no state expanded whole on
    // it, and the cycle condition undoes the reduction at every state.
    // Left out, `x` climbs to 2 and only then does `y` move: a staircase.
    let r = agree(AGAIN, "SPECIFICATION Spec\n");
    assert!(
        matches!(r.whole.0, Verdict::NoError { .. }),
        "{:?}",
        r.whole.0
    );
    assert_eq!(r.whole.1.states, 6, "x in 0..2 and y in 0..1");
    assert_eq!(r.reduced.1.states, 4, "(0, 0), (1, 0), (2, 0) and (2, 1)");
    assert_eq!(r.audited.1.states, 4);
    assert!(r.reduced.1.not_reduced.is_none(), "{:?}", r.reduced.1);
}

#[test]
fn a_violation_behind_a_step_that_returns_to_the_state_is_found() {
    // `Q` writes what the invariant reads, so it is never in a proper ample
    // set; the postponed `Q` is taken at the top of the staircase, where the
    // loop alone is left of `P` and the state goes whole.
    let src = r#"
---- MODULE Behind ----
VARIABLE x, z
Init == x = 0 /\ z = 0
P == \/ (x < 2 /\ x' = x + 1 /\ z' = z)
    \/ (x' = x /\ z' = z)
Q == z # 1 /\ z' = 1 /\ x' = x
Next == P \/ Q
Inv == z # 1
Spec == Init /\ [][Next]_<<x, z>>
====
"#;
    let r = agree(src, "SPECIFICATION Spec\nINVARIANT Inv\n");
    assert_eq!(kind(&r.whole.0), "Invariant Inv", "{:?}", r.whole.0);
    assert_eq!(kind(&r.reduced.0), "Invariant Inv", "{:?}", r.reduced.0);
    assert_eq!(r.reduced.1.states, 4, "found at (2, 1): {:?}", r.reduced.1);
}

/// One process with a step and a loop under one binder: a group. `loop`
/// is `loop_reads`, which reads what the step writes, or nothing.
fn group(loop_reads: &str) -> String {
    format!(
        r#"
---- MODULE Group ----
VARIABLE x, y
One == {{1}}
Init == x = 0 /\ y = 0
Next == \/ \E self \in One : \/ (x < 2 /\ x' = x + 1 /\ y' = y)
                              \/ ({loop_reads} /\ x' = x /\ y' = y)
        \/ (y # 1 /\ y' = 1 /\ x' = x)
Spec == Init /\ [][Next]_<<x, y>>
====
"#
    )
}

#[test]
fn a_loop_the_moving_step_depends_on_stays_and_the_state_goes_whole() {
    // The step writes `x` and the loop reads it: not independent. Moving
    // the loop to the rest would break the one condition the theorem puts
    // on every pair across that line, so the loop stays in the ample set,
    // its self-loop closes a cycle, and the replay expands the state whole.
    let r = agree(&group("x < 9"), "SPECIFICATION Spec\n");
    assert_eq!(r.whole.1.states, 6);
    assert_eq!(r.reduced.1.states, 6, "{:?}", r.reduced.1);
    assert!(r.reduced.1.replays >= 2, "{:?}", r.reduced.1);
}

#[test]
fn a_loop_independent_of_the_moving_step_leaves_the_group() {
    // The same group with a loop that reads nothing of `x`.
    let r = agree(&group("y < 9"), "SPECIFICATION Spec\n");
    assert_eq!(r.reduced.1.states, 4, "{:?}", r.reduced.1);
    assert_eq!(r.audited.1.states, 4);
}
