//! `--induct`: the solver's 1-induction of the state invariants, asked once
//! the explicit search has shown itself long. A proof holds of every
//! reachable state – the search walks the same states – and the invariant
//! leaves from there; everything else stays, and the verdict is the
//! search's own. The base case is the search's own evaluation of the
//! initial states, and a search that ends before the gate never asks.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Proved, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

type Fairness<'a> = [nixie_tla_syntax::FairnessClause<'a>];

/// Lower `src` under `cfg` and hand the closure what a check is given.
#[allow(clippy::too_many_arguments)]
fn with_spec<T>(
    src: &str,
    cfg: &str,
    f: impl FnOnce(
        &LoadedSpec,
        &nixie_tla_syntax::Module,
        &SpecRoles<'_>,
        &Fairness<'_>,
        &nixie_tla_syntax::TlcConfig,
    ) -> T,
) -> T {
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
    f(&spec, module, &roles, &form.fairness, &config)
}

#[allow(clippy::too_many_arguments)]
fn prepare<'a>(
    spec: &'a LoadedSpec,
    module: &'a nixie_tla_syntax::Module,
    roles: &'a SpecRoles<'a>,
    fairness: &'a [nixie_tla_syntax::FairnessClause<'a>],
    config: &'a nixie_tla_syntax::TlcConfig,
    invariants: &'a [String],
) -> explicit::Spec<'a> {
    explicit::Spec::prepare(spec, module, roles, invariants, &[], fairness, config)
        .unwrap_or_else(|e| panic!("prepares: {e}"))
}

fn options(cfg: &str, reduce: bool) -> Options {
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        reduce,
        ..Options::default()
    }
}

fn run(spec: &explicit::Spec, cfg: &str) -> (Verdict, Stats) {
    let mut stats = Stats::default();
    (
        explicit::check(spec, &options(cfg, false), &mut stats),
        stats,
    )
}

/// A counter that stops at 3 and a second that stops at 2. `NonNeg` and
/// `Bound` are inductive; `NeverTwo` is inductive only where it holds.
const COUNTER: &str = r#"
---- MODULE Counter ----
VARIABLE x, n
Init == x = 0 /\ n = 0
Next == \/ (x < 3 /\ x' = x + 1 /\ n' = n)
        \/ (n < 2 /\ n' = n + 1 /\ x' = x)
NonNeg == x >= 0 /\ n >= 0
Bound == x <= 3 /\ n <= 2
NeverTwo == x # 2
Spec == Init /\ [][Next]_<<x, n>>
====
"#;

#[test]
fn an_inductive_invariant_is_proved_and_one_that_is_not_stays() {
    let cfg = "SPECIFICATION Spec\nINVARIANT NonNeg\nINVARIANT Bound\nINVARIANT NeverTwo\n";
    with_spec(COUNTER, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        assert_eq!(
            whole.state_invariant_names(),
            vec!["NonNeg", "Bound", "NeverTwo"]
        );
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        let mut proved: Vec<&str> = asked.proved.iter().map(|p| p.name.as_str()).collect();
        proved.sort();
        assert_eq!(proved, vec!["Bound", "NonNeg"], "{asked:?}");
        assert!(
            asked.proved.iter().all(|p| p.with.is_empty()),
            "each holds on its own: {asked:?}"
        );
        assert_eq!(asked.remaining, vec!["NeverTwo"], "{asked:?}");
        assert!(
            asked
                .notes
                .iter()
                .any(|n| n.contains("`NeverTwo` is not 1-inductive")),
            "{asked:?}"
        );
        // What is left finds what everything finds, at the same state.
        let left = prepare(spec, module, roles, fairness, config, &asked.remaining);
        let (a, sa) = run(&whole, cfg);
        let (b, sb) = run(&left, cfg);
        assert!(matches!(a, Verdict::Invariant { .. }), "{a:?}");
        assert!(matches!(b, Verdict::Invariant { .. }), "{b:?}");
        assert_eq!(sa.states, sb.states);
    });
}

#[test]
fn an_invariant_inductive_only_under_another_is_proved_with_it() {
    // `NeedsB` fails one step out of `(0, 0)`, which `BIsOne` rules out.
    // Alone it is refuted; with `BIsOne` it holds, and both are proved.
    let src = r#"
---- MODULE Under ----
VARIABLE a, b
Init == a = 0 /\ b = 1
Next == a = 0 /\ a' = 1 /\ b' = b
NeedsB == a = 1 => b = 1
BIsOne == b = 1
Spec == Init /\ [][Next]_<<a, b>>
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT NeedsB\nINVARIANT BIsOne\n";
    with_spec(src, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert!(asked.remaining.is_empty(), "{asked:?}");
        let by = |n: &str| asked.proved.iter().find(|p| p.name == n);
        assert_eq!(
            by("BIsOne").map(|p| p.with.clone()),
            Some(vec![]),
            "{asked:?}"
        );
        assert_eq!(
            by("NeedsB").map(|p| p.with.clone()),
            Some(vec!["BIsOne".to_string()]),
            "{asked:?}"
        );
        assert!(
            asked
                .notes
                .iter()
                .any(|n| n.contains("`NeedsB` is not 1-inductive")),
            "{asked:?}"
        );
        // Nothing is left to check, but for the deadlocks – and the state
        // after the one step has no successor, with or without the
        // invariants.
        let left = prepare(spec, module, roles, fairness, config, &asked.remaining);
        assert!(left.state_invariant_names().is_empty());
        let a = run(&whole, cfg).0;
        let b = run(&left, cfg).0;
        assert!(matches!(a, Verdict::Deadlock { .. }), "{a:?}");
        assert!(matches!(b, Verdict::Deadlock { .. }), "{b:?}");
    });
}

#[test]
fn an_invariant_an_initial_state_breaks_is_never_proved() {
    // `Small` and `Big` are false in the only initial state: the base case
    // finds that by evaluation, and the solver is not asked at all.
    let src = r#"
---- MODULE BadStart ----
VARIABLE x
Init == x = 5
Next == x' = x
Small == x < 3
Big == x > 100
Spec == Init /\ [][Next]_<<x>>
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Small\nINVARIANT Big\n";
    with_spec(src, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert!(asked.proved.is_empty(), "{asked:?}");
        assert_eq!(asked.remaining, vec!["Small", "Big"], "{asked:?}");
        assert_eq!(
            asked
                .notes
                .iter()
                .filter(|n| n.contains("fails in an initial state"))
                .count(),
            2,
            "{asked:?}"
        );
        let (v, stats) = run(&whole, cfg);
        assert!(matches!(v, Verdict::Invariant { .. }), "{v:?}");
        assert_eq!(stats.states, 1, "the initial state is the violation");
    });
}

#[test]
fn an_invariant_the_encoder_cannot_take_leaves_the_others_being_asked() {
    // `Seq(Nat)` has no enumeration. `IsSeq` stays, by evaluation or by
    // the encoder; the trivial invariant beside it is still asked, and
    // proved.
    let src = r#"
---- MODULE SeqOf ----
VARIABLE q
Init == q = <<>>
Next == q' = Append(q, 1)
IsSeq == q \in Seq(Nat)
AlwaysTrue == TRUE
Spec == Init /\ [][Next]_<<q>>
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT IsSeq\nINVARIANT AlwaysTrue\n";
    with_spec(src, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert_eq!(
            asked
                .proved
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>(),
            vec!["AlwaysTrue"],
            "{asked:?}"
        );
        assert_eq!(asked.remaining, vec!["IsSeq"], "{asked:?}");
        assert!(
            asked.notes.iter().any(|n| n.contains("`IsSeq`")),
            "{asked:?}"
        );
    });
}

#[test]
fn a_specification_with_no_state_invariant_is_asked_of_nothing() {
    // An action invariant alone, and a bounded one: the induction is for
    // state invariants.
    let src = r#"
---- MODULE Steps ----
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Grows == x' >= x
Spec == Init /\ [][Next]_<<x>>
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Grows\nCHECK_DEADLOCK FALSE\n";
    with_spec(src, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        assert!(whole.state_invariant_names().is_empty());
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert!(
            asked.proved.is_empty() && asked.remaining.is_empty(),
            "{asked:?}"
        );
        assert!(!asked.notes.is_empty());
        assert!(matches!(run(&whole, cfg).0, Verdict::NoError { .. }));
    });
}

#[test]
fn the_induction_is_relative_to_the_state_constraints_as_the_search_is() {
    // `Init` allows `x = 5`, which `Small` rules out; `CONSTRAINT Small`
    // rules it out of the model too. Under the constraint the initial
    // states are sound and the invariant is inductive; without it, the
    // base case finds the state and nothing is asked.
    let src = r#"
---- MODULE Constrained ----
VARIABLE x
Init == x \in {0, 5}
Next == x' = x
Small == x < 3
Spec == Init /\ [][Next]_<<x>>
====
"#;
    let with = "SPECIFICATION Spec\nINVARIANT Small\nCONSTRAINT Small\n";
    let without = "SPECIFICATION Spec\nINVARIANT Small\n";
    with_spec(src, with, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert_eq!(asked.remaining, Vec::<String>::new(), "{asked:?}");
        let left = prepare(spec, module, roles, fairness, config, &asked.remaining);
        assert!(matches!(run(&left, with).0, Verdict::NoError { .. }));
    });
    with_spec(src, without, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let asked = explicit::inductive(&whole, spec, module, roles, config);
        assert!(asked.proved.is_empty(), "{asked:?}");
        assert!(matches!(run(&whole, without).0, Verdict::Invariant { .. }));
    });
}

/// A counter to 60,000 with a step that returns to the state: 60,001
/// states, past the gate. `Bound` and `NonNeg` are inductive.
const LONG: &str = r#"
---- MODULE Long ----
VARIABLE x
Top == 60000
Init == x = 0
Next == \/ (x < Top /\ x' = x + 1)
        \/ (x' = x)
Bound == x <= Top
NonNeg == x >= 0
Spec == Init /\ [][Next]_<<x>>
====
"#;

#[test]
fn a_search_that_ends_before_the_gate_never_asks() {
    let cfg = "SPECIFICATION Spec\nINVARIANT NonNeg\n";
    with_spec(COUNTER, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let mut asked = 0;
        let mut stats = Stats::default();
        let v = explicit::check_inductively(&whole, &options(cfg, false), &mut stats, &mut |_| {
            asked += 1;
            Vec::new()
        });
        assert!(
            matches!(v, Verdict::Deadlock { .. }),
            "the counter stops: {v:?}"
        );
        assert_eq!(asked, 0);
        assert!(stats.induction_at.is_none(), "{stats:?}");
    });
}

#[test]
fn once_the_search_is_long_the_solver_is_asked_once_and_what_it_proved_leaves() {
    // The gate is read before a state is expanded. With the 50,000 states
    // `0..=49,999` found, both invariants were evaluated on each; from the
    // next one on, `Bound` is not.
    let cfg = "SPECIFICATION Spec\nINVARIANT Bound\nINVARIANT NonNeg\n";
    with_spec(LONG, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let plain = run(&whole, cfg);
        assert!(matches!(plain.0, Verdict::NoError { .. }));
        assert_eq!(plain.1.states, 60_001, "x in 0..=60,000");
        assert_eq!(plain.1.invariant_evaluations, 2 * 60_001);

        let mut asked = 0;
        let mut stats = Stats::default();
        let v = explicit::check_inductively(&whole, &Options::default(), &mut stats, &mut |_| {
            asked += 1;
            vec![Proved {
                name: "Bound".to_string(),
                with: Vec::new(),
            }]
        });
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(asked, 1);
        let at = explicit::INDUCT_GATE;
        assert_eq!(stats.induction_at, Some(at), "{stats:?}");
        assert_eq!(stats.states, 60_001, "the search goes on to the end");
        assert_eq!(
            stats.invariant_evaluations,
            2 * at + (60_001 - at),
            "`Bound` on the states before the gate alone: {stats:?}"
        );
    });
}

#[test]
fn a_violation_before_the_gate_ends_the_search_before_the_solver_is_asked() {
    let cfg = "SPECIFICATION Spec\nINVARIANT NeverTwo\n";
    with_spec(COUNTER, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let mut asked = 0;
        let mut stats = Stats::default();
        let v = explicit::check_inductively(&whole, &Options::default(), &mut stats, &mut |_| {
            asked += 1;
            Vec::new()
        });
        assert!(matches!(v, Verdict::Invariant { .. }), "{v:?}");
        assert_eq!(asked, 0);
    });
}

/// Five processes climbing to 9, in two phases: 200,000 states. `LocalOK`
/// reads what every action writes, so nothing is invisible to it; once it
/// is proved and leaves, the staircase is all that is left.
const WIDE: &str = r#"
---- MODULE Wide ----
VARIABLE c, phase
Top == 9
Procs == 1..5
Init == c = [p \in Procs |-> 0] /\ phase = 0
Next == \/ \E self \in Procs : (c[self] < Top /\ c' = [c EXCEPT ![self] = c[self] + 1] /\ phase' = phase)
        \/ (phase = 0 /\ phase' = 1 /\ c' = c)
LocalOK == \A p \in Procs : c[p] <= Top
PhaseOK == phase <= 1
Spec == Init /\ [][Next]_<<c, phase>>
====
"#;

#[test]
fn what_the_solver_proves_lets_the_reduction_start_at_the_gate() {
    let cfg = "SPECIFICATION Spec\nINVARIANT LocalOK\nINVARIANT PhaseOK\nCHECK_DEADLOCK FALSE\n";
    with_spec(WIDE, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let plain = run(&whole, cfg);
        assert!(matches!(plain.0, Verdict::NoError { .. }), "{:?}", plain.0);
        assert_eq!(plain.1.states, 200_000, "10^5 cells times 2 phases");
        // `--reduce` alone: `LocalOK` keeps every action visible.
        let mut blind = Stats::default();
        let v = explicit::check(&whole, &options(cfg, true), &mut blind);
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(blind.states, 200_000, "{blind:?}");
        assert!(blind.not_reduced.is_some(), "{:?}", blind.not_reduced);
        // With the proof at the gate, the search goes over to the staircase.
        let mut asked = 0;
        let mut stats = Stats::default();
        let v = explicit::check_inductively(&whole, &options(cfg, true), &mut stats, &mut |_| {
            asked += 1;
            vec![Proved {
                name: "LocalOK".to_string(),
                with: Vec::new(),
            }]
        });
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(asked, 1);
        assert!(stats.induction_at.is_some(), "{stats:?}");
        assert!(stats.not_reduced.is_none(), "{:?}", stats.not_reduced);
        // The search is replayed from the first state with the reduction,
        // as a cycle condition replays it: the staircase, not the gate's
        // prefix and then a staircase.
        assert!(stats.states < 100, "{} states, {:?}", stats.states, stats);
        assert!(stats.reduced > 0, "{stats:?}");
        assert!(stats.replays >= 2, "{stats:?}");
    });
}

#[test]
fn the_real_solver_is_asked_at_the_gate_and_its_proof_stands() {
    // End to end, solver and all: on the long counter `Bound` and `NonNeg`
    // are proved at the gate and the verdict is the plain search's.
    let cfg = "SPECIFICATION Spec\nINVARIANT Bound\nINVARIANT NonNeg\n";
    with_spec(LONG, cfg, |spec, module, roles, fairness, config| {
        let whole = prepare(spec, module, roles, fairness, config, &config.invariants);
        let mut proved: Vec<Option<usize>> = Vec::new();
        let mut stats = Stats::default();
        let v = explicit::check_inductively(&whole, &Options::default(), &mut stats, &mut |s| {
            let answer = explicit::inductive(s, spec, module, roles, config);
            assert!(answer.remaining.is_empty(), "{answer:?}");
            answer.proved
        });
        proved.push(stats.induction_at);
        assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
        assert_eq!(proved, vec![Some(explicit::INDUCT_GATE)]);
        assert_eq!(stats.states, 60_001);
        assert_eq!(
            stats.invariant_evaluations,
            2 * explicit::INDUCT_GATE,
            "nothing evaluated once both left: {stats:?}"
        );
    });
}
