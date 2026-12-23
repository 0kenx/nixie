//! The explicit-state engine (`--engine=explicit`): every reachable state
//! enumerated, as TLC enumerates them, and the verdicts that follow – a
//! proof for the configuration, a shortest counterexample, a deadlock, a
//! fair lasso.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// Check `src` under the configuration `cfg` with the explicit engine.
fn run(src: &str, cfg: &str) -> (Verdict, Stats) {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    run_loaded(&spec, cfg)
}

/// A loaded specification under the configuration `cfg`.
fn run_loaded(spec: &LoadedSpec, cfg: &str) -> (Verdict, Stats) {
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let replaced = |n: &str| {
        config
            .replacements
            .get(n)
            .filter(|r| r.module.is_none())
            .and_then(|r| nixie_tla_syntax::visible_definition(spec, module, &r.to))
            .filter(|d| d.params.is_empty())
    };
    let form = nixie_tla_syntax::safety_form_configured(
        spec,
        module,
        &nixie_tla_syntax::check_spec(spec),
        name,
        &constant,
        &replaced,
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
        spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    let opts = Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        ..Options::default()
    };
    let mut stats = Stats::default();
    let v = explicit::check(&prepared, &opts, &mut stats);
    (v, stats)
}

/// A counter to 3 by ones or twos, then it stays.
const COUNTER: &str = r"
---- MODULE Counter ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \/ x < 3 /\ \E d \in {1, 2} : x' = x + d /\ x' <= 3
        \/ x = 3 /\ x' = 3
Spec == Init /\ [][Next]_x
Bounded == x <= 3
NotTwo == x # 2
Monotone == x' >= x
====
";

#[test]
fn every_reachable_state_is_explored_and_an_invariant_proved() {
    let (v, st) = run(COUNTER, "SPECIFICATION Spec\nINVARIANT Bounded\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 4, "0, 1, 2, 3");
    // TLC's depth: the initial state is at depth 1; 3 is two steps away.
    assert_eq!(st.depth, 3);
}

#[test]
fn a_violation_comes_with_a_shortest_trace() {
    let (v, _) = run(COUNTER, "SPECIFICATION Spec\nINVARIANT NotTwo\n");
    let Verdict::Invariant { name, trace } = v else {
        panic!("expected an invariant violation, got {v:?}");
    };
    assert_eq!(name, "NotTwo");
    // 0 -> 2 directly: the breadth-first search finds the shortest.
    let xs: Vec<String> = trace
        .states
        .iter()
        .map(|s| s[&nixie_tla::Name::from("x")].to_string())
        .collect();
    assert_eq!(xs, ["0", "2"]);
}

#[test]
fn a_state_with_no_successor_is_a_deadlock_unless_unchecked() {
    let stuck = COUNTER.replace("\\/ x = 3 /\\ x' = 3", "\\/ FALSE");
    let (v, _) = run(&stuck, "SPECIFICATION Spec\n");
    let Verdict::Deadlock { trace } = v else {
        panic!("expected a deadlock, got {v:?}");
    };
    assert_eq!(
        trace
            .states
            .last()
            .map(|s| s[&nixie_tla::Name::from("x")].to_string())
            .as_deref(),
        Some("3")
    );
    let (v, _) = run(&stuck, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
}

#[test]
fn an_action_invariant_is_checked_on_every_step() {
    let down = COUNTER.replace("\\/ x = 3 /\\ x' = 3", "\\/ x = 3 /\\ x' = 0");
    let (v, _) = run(&down, "SPECIFICATION Spec\nINVARIANT Monotone\n");
    assert!(
        matches!(&v, Verdict::ActionInvariant { name, .. } if name == "Monotone"),
        "{v:?}"
    );
}

#[test]
fn a_constraint_bounds_the_states_explored() {
    let src = r"
---- MODULE Unbounded ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Small == x <= 5
====
";
    let (v, st) = run(
        src,
        "SPECIFICATION Spec\nCONSTRAINT Small\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 6, "0..5; 6 is outside the model");
}

/// The response property of `unbounded.rs`'s handoff: under `WF_x(Next)`
/// the request is answered; the reverse response never is.
const HANDOFF: &str = r"
---- MODULE Handoff ----
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 2) \/ (x = 2 /\ x' = 2)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Plain == Init /\ [][Next]_x
Answered == [](x = 0 => <>(x = 1))
Unanswered == [](x = 1 => <>(x = 0))
Leads == (x = 0) ~> (x = 2)
EachLeads == \A v \in {0, 1} : (x = v) ~> (x = 2)
====
";

#[test]
fn a_response_is_proved_under_fairness_and_violated_without() {
    let (v, _) = run(HANDOFF, "SPECIFICATION Spec\nPROPERTY Answered\n");
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved == &["Answered".to_string()]),
        "{v:?}"
    );
    // Without fairness, staying at 0 forever is a behaviour.
    let (v, _) = run(HANDOFF, "SPECIFICATION Plain\nPROPERTY Answered\n");
    let Verdict::Property {
        trace, cycle_at, ..
    } = v
    else {
        panic!("expected the stuttering lasso, got {v:?}");
    };
    assert_eq!(
        trace.states[cycle_at][&nixie_tla::Name::from("x")].to_string(),
        "0"
    );
}

#[test]
fn a_fair_violating_lasso_is_found_and_verified() {
    let (v, _) = run(HANDOFF, "SPECIFICATION Spec\nPROPERTY Unanswered\n");
    let Verdict::Property {
        trace, cycle_at, ..
    } = v
    else {
        panic!("expected a lasso, got {v:?}");
    };
    // Fair: the loop is at 2, where the step does not change `x`.
    assert_eq!(
        trace.states[cycle_at][&nixie_tla::Name::from("x")].to_string(),
        "2"
    );
}

#[test]
fn leads_to_and_a_quantified_temporal_formula_are_read_as_tlc_reads_them() {
    let (v, _) = run(HANDOFF, "SPECIFICATION Spec\nPROPERTIES Leads EachLeads\n");
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.len() == 2),
        "{v:?}"
    );
}

#[test]
fn a_recursive_operator_in_the_action_is_evaluated() {
    let src = r"
---- MODULE Closure ----
EXTENDS Integers
VARIABLES src, seen
Ids == 1..4
RECURSIVE Reach(_)
Reach(S) == LET T == S \cup {d \in Ids : src[d] \cap S # {}} IN IF T = S THEN S ELSE Reach(T)
Init == src = [d \in Ids |-> {}] /\ seen = {}
Next == \E d \in Ids, s \in Ids :
            /\ d # s /\ src[d] = {} /\ s \notin Reach({d})
            /\ src' = [src EXCEPT ![d] = {s}]
            /\ seen' = Reach({1})
Spec == Init /\ [][Next]_<<src, seen>>
\* Nothing is derived, transitively, from what it is derived from.
Acyclic == \A d \in Ids : \A s \in src[d] : s \notin Reach({d})
====
";
    let (v, st) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT Acyclic\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert!(st.states > 1);
}

#[test]
fn an_implication_in_an_action_is_a_guard_that_short_circuits() {
    // `o # 0 => f[o] = 1`: with `o = 0` the right side is outside `f`'s
    // domain, and is not evaluated – as TLC does not evaluate it.
    let src = r"
---- MODULE Guard ----
EXTENDS Integers
VARIABLE x
f == [i \in {1} |-> 1]
Init == x = 0
Next == \E o \in {0, 1} : (o # 0 => f[o] = 1) /\ x' = o
Spec == Init /\ [][Next]_x
====
";
    let (v, st) = run(src, "SPECIFICATION Spec\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 2);
}

#[test]
fn reading_a_successor_before_assigning_it_is_refused_by_name() {
    let src = r"
---- MODULE Order ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y' = x' + 1 /\ x' = 1
Spec == Init /\ [][Next]_<<x, y>>
====
";
    let (v, _) = run(src, "SPECIFICATION Spec\n");
    let Verdict::Unknown(why) = v else {
        panic!("expected the read refused, got {v:?}");
    };
    assert!(why.contains("`x'`"), "{why}");
}

#[test]
fn enabled_is_answered_by_enumerating_the_actions_successors() {
    let src = r"
---- MODULE Moves ----
EXTENDS Integers
VARIABLE x
Up == x < 3 /\ x' = x + 1
Down == x > 0 /\ x' = x - 1
Init == x = 0
Next == Up \/ Down
Spec == Init /\ [][Next]_x
CanMove == ENABLED Next
UpUnlessTop == x < 3 => ENABLED Up
AlwaysUp == ENABLED Up
====
";
    let (v, st) = run(src, "SPECIFICATION Spec\nINVARIANTS CanMove UpUnlessTop\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 4);
    let (v, _) = run(src, "SPECIFICATION Spec\nINVARIANT AlwaysUp\n");
    let Verdict::Invariant { name, trace } = v else {
        panic!("expected `AlwaysUp` violated at 3, got {v:?}");
    };
    assert_eq!(name, "AlwaysUp");
    assert_eq!(
        trace
            .states
            .last()
            .map(|s| s[&nixie_tla::Name::from("x")].to_string())
            .as_deref(),
        Some("3")
    );
}

/// `p'` in the action of an `ENABLED` is what the `LET` around it defines `p`
/// as, read in the successor asked for: not the value `p` has, nor a name
/// that has none where nothing read `p` before. The verdicts and the counts
/// of states are TLC's.
#[test]
fn enabled_reads_the_lets_around_it_as_they_are_defined() {
    let src = r"
---- MODULE LetEnabled ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x < 3 /\ x' = x + 1 /\ y' = y
Side == y < 2 /\ y' = y + 1 /\ x' = x
Next == Up \/ Side
Spec == Init /\ [][Next]_vars
Used == LET p == x IN p = 3 \/ ENABLED (Up /\ p' = p + 1)
Unused == LET p == x IN x = 3 \/ ENABLED (Up /\ p' = x + 1)
Inner == LET p == x
             q == p + y
         IN q = 5 \/ x = 3 \/ ENABLED (Up /\ q' = q + 1)
Over == LET p == x + y IN p = 5 \/ x = 3 \/ ENABLED (Up /\ (p + x)' = p + x + 2)
Each == \A k \in 0..2 : LET p == x + k IN p >= 3 \/ ENABLED (Up /\ p' = p + 1)
Op(a) == ENABLED (Next /\ a' > a)
ByOp == x = 3 \/ Op(x)
Value == LET p == x + 1 IN x = 3 \/ ENABLED (Up /\ x' = p)
Nested == LET p == x IN x = 3 \/ ENABLED (Up /\ (p = 0 => ENABLED (Up /\ p' = 1)))
BadUsed == LET p == x IN p = 0 \/ ~ENABLED (Up /\ p' = p + 1)
BadUnused == LET p == x IN y = 0 \/ ~ENABLED (Up /\ p' = x + 1)
BadInner == LET p == x
                q == p + y
            IN q < 3 \/ ~ENABLED (Up /\ q' = q + 1)
Step == [][LET p == x IN ENABLED (Up /\ p' = p + 1) \/ p = 3]_vars
BadStep == [][LET p == x IN p' = p \/ p = 0 \/ ~ENABLED (Up /\ p' = p + 1)]_vars
====
";
    for holds in [
        "Used", "Unused", "Inner", "Over", "Each", "ByOp", "Value", "Nested",
    ] {
        let cfg = format!("SPECIFICATION Spec\nINVARIANT {holds}\nCHECK_DEADLOCK FALSE\n");
        let (v, st) = run(src, &cfg);
        assert!(matches!(v, Verdict::NoError { .. }), "{holds}: {v:?}");
        assert_eq!(st.states, 12, "{holds}");
    }
    for (fails, states) in [("BadUsed", 2), ("BadUnused", 3), ("BadInner", 8)] {
        let cfg = format!("SPECIFICATION Spec\nINVARIANT {fails}\nCHECK_DEADLOCK FALSE\n");
        let (v, st) = run(src, &cfg);
        let Verdict::Invariant { name, .. } = v else {
            panic!("expected `{fails}` violated, got {v:?}");
        };
        assert_eq!((name.as_str(), st.states), (fails, states));
    }
    let (v, st) = run(
        src,
        "SPECIFICATION Spec\nPROPERTY Step\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.len() == 1),
        "{v:?}"
    );
    assert_eq!(st.states, 12);
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nPROPERTY BadStep\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        !matches!(v, Verdict::NoError { .. } | Verdict::Unknown(_)),
        "{v:?}"
    );
}

#[test]
fn per_process_fairness_under_a_condition_is_decided_per_instance() {
    let src = r"
---- MODULE Both ----
EXTENDS Integers
VARIABLE c
Procs == {1, 2}
Inc(p) == c[p] = 0 /\ c' = [c EXCEPT ![p] = 1]
Init == c = [p \in Procs |-> 0]
Next == \E p \in Procs : Inc(p)
Branches == Init /\ [][Next]_c /\ \A p \in Procs : IF p = 1 THEN WF_c(Inc(p)) ELSE SF_c(Inc(p))
OnlyOne == Init /\ [][Next]_c /\ \A p \in Procs : p = 1 => WF_c(Inc(p))
Done == <>(c[1] = 1 /\ c[2] = 1)
====
";
    let (v, _) = run(
        src,
        "SPECIFICATION Branches\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.len() == 1),
        "both processes are fair, one weakly, one strongly: {v:?}"
    );
    let (v, _) = run(
        src,
        "SPECIFICATION OnlyOne\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Property {
        trace, cycle_at, ..
    } = v
    else {
        panic!("process 2 is not fair, so it may never move: {v:?}");
    };
    assert_eq!(
        trace.states[cycle_at][&nixie_tla::Name::from("c")].to_string(),
        "<<1, 0>>"
    );
}

#[test]
fn a_constant_definition_is_kept_and_a_bound_one_is_not() {
    // `Table` is ground and kept for the run; `Row(i)` is rebuilt per `i`
    // and `Sum` per state. A value kept for the wrong scope would collapse
    // the three rows into one, or freeze `Sum` at its first state.
    let src = r"
---- MODULE Rows ----
EXTENDS Integers
VARIABLE x, s
Table == [k \in 1..3 |-> k * 10]
Row(i) == [j \in 1..3 |-> IF j = i THEN Table[i] ELSE 0]
Sum(f) == f[1] + f[2] + f[3]
Init == x = [j \in 1..3 |-> 0] /\ s = 0
Next == \E i \in 1..3 : x' = Row(i) /\ s' = Sum(x')
Spec == Init /\ [][Next]_<<x, s>>
SumAgrees == s = Sum(x)
====
";
    let (v, st) = run(src, "SPECIFICATION Spec\nINVARIANT SumAgrees\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 4, "the initial state and one per row");
}

#[test]
fn a_let_recursive_operator_is_called_with_the_names_around_it() {
    // Each `Sum` call below passes the same set; only the `f` its `Add`
    // reads differs. A value kept by the arguments alone would give every
    // `g` the first one's sum.
    let src = r"
---- MODULE Sums ----
EXTENDS Integers
VARIABLE n
Sum(f, S) ==
    LET RECURSIVE Add(_)
        Add(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + Add(T \ {x})
    IN Add(S)
Init == n = 0
Next == n < 2 /\ n' = n + 1
Spec == Init /\ [][Next]_n
Scaled == \A g \in 1..3 : Sum([i \in 1..2 |-> i * g + n], 1..2) = 3 * g + 2 * n
====
";
    let (v, st) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT Scaled\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 3);
}

const STEPS: &str = r"
---- MODULE Steps ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Jump == x' = 5
Free == Init /\ [][Next]_x
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x /\ WF_x(Jump)
Grows == [][x' = x + 1]_x
Small == [][x' < 3]_x
Below == [](x < 2)
GrowsAndEnds == [][x' = x + 1]_x /\ <>(x = 3)
====
";

#[test]
fn a_safety_property_is_checked_on_every_step_and_state() {
    // Proved outright, and with a liveness conjunct on the graph.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Fair\nPROPERTIES Grows GrowsAndEnds\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.len() == 2),
        "{v:?}"
    );
    // A step that fails `[A]_v`: the path to it, through the step, as TLC
    // reports an implied action.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Free\nPROPERTY Small\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Safety {
        name,
        trace,
        step: true,
    } = v
    else {
        panic!("expected `Small` violated on the step to 3, got {v:?}");
    };
    assert_eq!(name, "Small");
    assert_eq!(trace.states.len(), 4);
    assert_eq!(
        trace.states[3][&nixie_tla::Name::from("x")].to_string(),
        "3"
    );
    // A state that fails `[]P`: an implied invariant.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Free\nPROPERTY Below\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Safety {
        name,
        trace,
        step: false,
    } = v
    else {
        panic!("expected `Below` violated at 2, got {v:?}");
    };
    assert_eq!(name, "Below");
    assert_eq!(trace.states.len(), 3);
    assert_eq!(
        trace.states[2][&nixie_tla::Name::from("x")].to_string(),
        "2"
    );
}

/// A property's `[]P` and `[][A]_v` conjuncts are implied invariants and
/// implied actions: TLC checks them on every state and step and reports the
/// violation where it is, whatever fairness the specification states
/// (`SpecProcessor.processConfigProps` for the split, `doNextCheckImplied`
/// for the check). So does this engine.
///
/// Deferred to the graph search under fairness – exact, since the path may
/// lie on no fair behaviour – they were never decided on a graph without
/// end: mitos's `Boxes.SteerIntoAny`, a mutant, was `Unknown` after fifty
/// million states where TLC reports the violation at depth 4, and its
/// `Allowance.NoBackoff` likewise.
#[test]
fn a_property_s_safety_conjuncts_are_reported_whatever_the_fairness() {
    // Fair: the step to 3 lies on a fair behaviour.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Fair\nPROPERTY Small\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::Safety { name, step: true, .. } if name == "Small"),
        "{v:?}"
    );
    // `WF_x(Jump)`: `Jump` is enabled everywhere and no step takes it, so
    // no behaviour is fair at all. The step that fails `Small` lies on no
    // fair behaviour, and TLC reports it all the same – as does this engine.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Unfair\nPROPERTY Small\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Safety {
        name,
        trace,
        step: true,
    } = v
    else {
        panic!("expected `Small` violated on the step to 3, got {v:?}");
    };
    assert_eq!(name, "Small");
    assert_eq!(trace.states.len(), 4);
    // And the `[]P` conjunct, as an implied invariant: at 2.
    let (v, _) = run(
        STEPS,
        "SPECIFICATION Unfair\nPROPERTY Below\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Safety {
        name,
        trace,
        step: false,
    } = v
    else {
        panic!("expected `Below` violated at 2, got {v:?}");
    };
    assert_eq!(name, "Below");
    assert_eq!(trace.states.len(), 3);
}

/// The specification's fairness reached through a named instance of no
/// parameters (mitos's `Ancestors`: `K == INSTANCE Kernel WITH th <- k_th,
/// …`, `Fairness == K!Fairness /\ WF_vars(Finish)`). The clause is read as
/// the node `K!Fairness`, and each of its `WF`/`SF` nodes is lowered through
/// the instance, under the substitution: the step is `y' = y + 1` on the
/// model's own variable. Lowered in the instantiated module's scope alone it
/// would read a variable the model does not have.
///
/// With the fairness assumed, the loop that stays at 0 is unfair – `Step` is
/// enabled there and never taken – and `Ends` holds; without it, that loop
/// is a counterexample.
#[test]
fn fairness_reached_through_a_named_instance_is_assumed_under_its_substitution() {
    let spec = loaded(
        &[
            (
                "Base",
                r"---- MODULE Base ----
VARIABLE x
Step == x < 3 /\ x' = x + 1
Fairness == WF_x(Step)
====",
            ),
            (
                "M",
                r"---- MODULE M ----
VARIABLE y
K == INSTANCE Base WITH x <- y
Init == y = 0
Next == K!Step \/ (y' = y)
vars == <<y>>
Fairness == K!Fairness
Spec == Init /\ [][Next]_vars /\ Fairness
Plain == Init /\ [][Next]_vars
Ends == <>(y > 0)
====",
            ),
        ],
        "M",
    );
    let (v, _) = run_loaded(
        &spec,
        "SPECIFICATION Spec\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.as_slice() == ["Ends"]),
        "{v:?}"
    );
    let (v, _) = run_loaded(
        &spec,
        "SPECIFICATION Plain\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(v, Verdict::Property { ref name, .. } if name == "Ends"),
        "{v:?}"
    );
}

/// A property whose antecedent assumes fairness (mitos's `RemoteSends`:
/// `AllTold == (~Cut /\ ~Mortal /\ Delivers) => \A w \in Writers : <>[](cs[w]
/// = "finished")`, with `Delivers` a conjunction of `SF_vars`). A behaviour
/// that violates it is one that satisfies the antecedent and not the claim,
/// and satisfying the antecedent is satisfying its fairness: the fairness is
/// assumed of that property's own search, beside the specification's, and
/// the other conjuncts of the antecedent stay as written.
const ANTECEDENT: &str = r#"
---- MODULE Antecedent ----
VARIABLE x
CONSTANT Cut
Init == x = 0
Deliver == x = 0 /\ x' = 1
Next == Deliver \/ (x' = x)
vars == <<x>>
Delivers == SF_vars(Deliver)
Spec == Init /\ [][Next]_vars
AllTold == (~Cut /\ Delivers) => <>(x = 1)
Undelivered == <>(x = 1)
====
"#;

#[test]
fn a_property_s_antecedent_fairness_is_assumed_of_its_own_search() {
    // The loop that stays at 0 is unfair under `SF_vars(Deliver)` – `Deliver`
    // is enabled there and never taken – so `AllTold` holds; the same claim
    // without the antecedent is violated by that loop.
    let (v, _) = run(
        ANTECEDENT,
        "SPECIFICATION Spec\nCONSTANTS Cut = FALSE\nPROPERTIES AllTold Undelivered\n\
         CHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(v, Verdict::Property { ref name, .. } if name == "Undelivered"),
        "{v:?}"
    );
    let (v, _) = run(
        ANTECEDENT,
        "SPECIFICATION Spec\nCONSTANTS Cut = FALSE\nPROPERTY AllTold\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved.as_slice() == ["AllTold"]),
        "{v:?}"
    );
    // The antecedent's other conjunct, read as written: with `Cut` true the
    // property holds of every behaviour, and nothing is assumed.
    let (v, _) = run(
        ANTECEDENT,
        "SPECIFICATION Spec\nCONSTANTS Cut = TRUE\nPROPERTIES AllTold Undelivered\n\
         CHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(v, Verdict::Property { ref name, .. } if name == "Undelivered"),
        "{v:?}"
    );
}

/// What follows a conjunct is walked inside it, once per member, so the
/// `LET`s of two conjuncts that branch must not share a name: with every
/// binder named by height they did, the second member of the first read the
/// second's value, and one of three states was lost without a word.
#[test]
fn two_conjuncts_that_branch_under_a_let_keep_their_values() {
    let src = r#"---- MODULE Lets ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ LET a == x + 10 IN \E m \in {1, 2} : a + m > 10 /\ y' = a + m
        /\ LET b == x - 50 IN \E n \in {1, 2} : b + n < 0
        /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
Seen == y \in {0, 11, 12}
NotLast == y # 12
====
"#;
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT Seen\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT NotLast\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::Invariant { .. }), "{v:?}");
}

/// Binders named by height share names, and a `LET` read under a `'` that it
/// was declared outside of is its definition, not what the environment has: a
/// `k` bound under the `'` was read as the `LET` of a guard before it
/// (`Stale`), or of the operator that reads an argument with the `'` in it
/// (`Forced`, `Exact`). The step was lost, and what it violates "proved".
#[test]
fn a_binder_under_a_prime_is_not_read_as_a_let_of_its_name() {
    let src = r#"---- MODULE Primed ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = {}
Stale == /\ LET low == x - 1 IN low < 5
         /\ x' = x + 1
         /\ y' = {k \in {1, 2, 3} : k > 0}
         /\ ({k \in {1, 2, 3} : k + x > 2})' = {k \in {1, 2, 3} : k + x + 1 > 2}
Read(v) == LET low == x - 1 IN low < 5 /\ v # {}
Forced == /\ x' = x + 1 /\ y' = y
          /\ Read(({k \in {1, 2, 3} : k + x > 2})')
Count(v) == LET low == 9 IN v = {2, 3} /\ low = 9
Exact == /\ x = 0 /\ x' = 1 /\ y' = {9}
         /\ Count(({k \in {1, 2, 3} : k + x > 2})')
SpecS == Init /\ [][Stale]_<<x, y>>
SpecF == Init /\ [][Forced]_<<x, y>>
SpecE == Init /\ [][Exact]_<<x, y>>
Low == x < 5
Zero == x = 0
====
"#;
    for (spec, inv) in [("SpecS", "Low"), ("SpecF", "Low"), ("SpecE", "Zero")] {
        let cfg = format!("SPECIFICATION {spec}\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
        let (v, _) = run(src, &cfg);
        assert!(matches!(v, Verdict::Invariant { .. }), "{spec}: {v:?}");
    }
}

/// A step conjunct's verdict is kept by what it reads, and it reads the
/// `x'` it equates: the second step out of `s = 1` has the `s` of the first and
/// another `x'`, and the property it breaks was reported proved. `Told` reads
/// it through a field, which was seen.
#[test]
fn a_step_that_breaks_an_equation_of_a_primed_variable_is_found() {
    let src = r#"---- MODULE Steps ----
EXTENDS Integers
VARIABLES s, x, other
Init == s = 0 /\ x = [o |-> "none"] /\ other = 0
Next == \/ s' = 1 /\ x' = [o |-> "none"] /\ UNCHANGED other
        \/ s = 1 /\ s' = s /\ x' = [o |-> "file"] /\ UNCHANGED other
Spec == Init /\ [][Next]_<<s, x, other>>
Kept == [][s = 1 => x' = [o |-> "none"]]_<<s, x, other>>
Not == [][s = 1 => x' # [o |-> "file"]]_<<s, x, other>>
Same == [][s = 1 => UNCHANGED x]_<<s, x, other>>
Told == [][s = 1 => x'.o = "none"]_<<s, x, other>>
====
"#;
    for p in ["Kept", "Not", "Same", "Told"] {
        let cfg = format!("SPECIFICATION Spec\nPROPERTY {p}\nCHECK_DEADLOCK FALSE\n");
        let (v, _) = run(src, &cfg);
        assert!(
            matches!(v, Verdict::Safety { ref name, .. } if name == p),
            "{p}: {v:?}"
        );
    }
}

/// A `LET RECURSIVE` operator reads what is bound around it: the names of the
/// quantifier and of the `LET` its call is under, which the engine renames by
/// height where nothing but evaluation reads them.
#[test]
fn a_recursive_operator_reads_the_binders_around_its_call() {
    let src = r#"---- MODULE Around ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {1, 2}
Next == \E e \in {3, 4} : x' = x \cup {e}
Spec == Init /\ [][Next]_x
Sum(f, S) ==
  LET RECURSIVE Add(_)
      Add(T) == IF T = {} THEN 0
                ELSE LET t == CHOOSE v \in T : \A w \in T : v <= w
                     IN f[t] + Add(T \ {t})
  IN Add(S)
Right == \A k \in {2, 3} : LET g == [i \in x |-> i * k]
                          IN Sum(g, x) = k * Sum([i \in x |-> i], x)
Wrong == \A k \in {2, 3} : LET g == [i \in x |-> i * k]
                          IN Sum(g, x) # 3 * 6
====
"#;
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT Right\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT Wrong\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::Invariant { .. }), "{v:?}");
}

/// A recursive operator reached through an instance with a `WITH` clause
/// (mitos's `Rows`: `C == INSTANCE Capabilities WITH life <- c_life, …`, and
/// Capabilities' `RECURSIVE Under(_)`, reached from `C!Revoke`). It is called
/// under the instance's substitution, as at the root, and not inlined into
/// the depth limit, which left `Next` unlowerable. The body reads the
/// substituted variable: lowered in the instantiated module's own scope it
/// would name one the model does not have.
#[test]
fn a_recursive_operator_is_called_through_a_substituting_instance() {
    let spec = loaded(
        &[
            (
                "Base",
                r"---- MODULE Base ----
VARIABLE src
RECURSIVE Under(_)
Under(S) == LET T == S \cup {e \in src : e \notin S} IN IF T = S THEN S ELSE Under(T)
Reach == Under({})
====",
            ),
            (
                "M",
                r"---- MODULE M ----
VARIABLE s, t
K == INSTANCE Base WITH src <- s
Init == s = {1, 2} /\ t = K!Reach()
Next == t' = t /\ s' = s
Whole == t = {1, 2}
Spec == Init /\ [][Next]_<<s, t>>
====",
            ),
        ],
        "M",
    );
    let (v, stats) = run_loaded(
        &spec,
        "SPECIFICATION Spec\nINVARIANT Whole\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(
        matches!(&v, Verdict::NoError { .. }) && stats.states == 1,
        "{v:?} {stats:?}"
    );
}

#[test]
fn a_kept_let_binding_is_read_where_it_is_and_never_stale() {
    // Each binding is entered before the branching its value depends on:
    // `Init` assigns `x` in branches inside the `LET` that reads it, and
    // `Next` assigns `x'` in branches inside the `LET` that reads it. A
    // value kept from the first branch would be stale in the second.
    // `Pick`'s `CHOOSE` over an empty set is never forced: TLC's `LET` is
    // lazy, and an eager one would fail where TLC does not.
    let src = r"
---- MODULE Lets ----
EXTENDS Integers
VARIABLE x, z
Init == LET y == x + 1 IN x \in {0, 1} /\ z = y
Next == LET w == x' * 10
            Pick == CHOOSE e \in {} : TRUE
            twice == z + z
        IN /\ x' \in {0, 1}
           /\ z' = IF x' > 5 THEN Pick ELSE w + twice - twice
Spec == Init /\ [][Next]_<<x, z>>
Agrees == z = IF x = 0 THEN 0 ELSE 10
InitAgrees == z = x + 1 \/ z = 10 * x
====
";
    let (v, st) = run(src, "SPECIFICATION Spec\nINVARIANT InitAgrees\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    // (0, 1), (1, 2), then (0, 0) and (1, 10).
    assert_eq!(st.states, 4);
}

/// `LET s == … IN … s'`: a binding read under a `'` is its definition read
/// in the successor. The guard `s # {}` forces `s` first, and the value it
/// keeps is the current state's; `s'` must not read it. `s`'s definition is
/// also a memoised loop-invariant subterm (it does not read `i`), and a
/// value kept for it must not answer the primed read either.
const PRIMED: &str = r"
---- MODULE Primed ----
EXTENDS Integers
VARIABLES x, y
Init == x = {1} /\ y = {2}
Next == \E i \in {1, 2, 3} : LET s == {e + 1 : e \in x}
                             IN  /\ i \notin x
                                 /\ s # {}
                                 /\ x' = x \cup {i}
                                 /\ y' = s'
Spec == Init /\ [][Next]_<<x, y>>
Follows == y = {e + 1 : e \in x}
====
";

#[test]
fn a_primed_let_binding_reads_the_successor() {
    let (v, st) = run(
        PRIMED,
        "SPECIFICATION Spec\nINVARIANT Follows\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 4, "{{1}}, {{1,2}}, {{1,3}}, {{1,2,3}}");
}

/// A pairwise invariant over records it builds in the loop: `Key(r1)` does
/// not read `r2`, so the engine keeps its value per input (a memoised
/// loop-invariant subterm). The set `made` is the same value in both
/// states – unchanged, it is shared – and only `flip` differs: a value kept
/// by `r1` alone would answer the second state with the first's keys and
/// miss the collision.
const KEYS: &str = r#"
---- MODULE Keys ----
VARIABLES made, flip
Key(r) == [k |-> r.k, o |-> IF flip THEN r.a ELSE 0]
Init == made = {[k |-> 1, a |-> 1], [k |-> 1, a |-> 2]} /\ flip = TRUE
Next == flip' = FALSE /\ UNCHANGED made
Spec == Init /\ [][Next]_<<made, flip>>
Distinct == \A r1, r2 \in made : Key(r1) = Key(r2) => r1 = r2
====
"#;

#[test]
fn a_kept_loop_invariant_value_is_kept_per_state() {
    let (v, _) = run(KEYS, "SPECIFICATION Spec\nINVARIANT Distinct\n");
    let Verdict::Invariant { name, trace } = v else {
        panic!("expected an invariant violation, got {v:?}");
    };
    assert_eq!(name, "Distinct");
    assert_eq!(trace.states.len(), 2, "the second state collides");
}

/// `UNCHANGED <<rest, w>>` is `<<rest, w>>' = <<rest, w>>` over one shared
/// node, and the unprimed side is a loop-invariant subterm of the loop over
/// `i`: memoised there, it must stay as it was under the prime, where the
/// successor enumeration reads the targets of the assignment by their
/// shape.
const NESTED_UNCHANGED: &str = r"
---- MODULE Nested ----
EXTENDS Integers
VARIABLES x, y, z, w
rest == <<y, z>>
Init == x = 0 /\ y = 0 /\ z = 0 /\ w = 0
Next == \E i \in {1, 2} : x' = (x + i) % 3 /\ UNCHANGED <<rest, w>>
Spec == Init /\ [][Next]_<<x, y, z, w>>
Ok == x \in 0..2
====
";

#[test]
fn a_memoised_subterm_is_not_wrapped_under_a_prime() {
    let (v, st) = run(NESTED_UNCHANGED, "SPECIFICATION Spec\nINVARIANT Ok\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 3);
}

/// A set of functions built as a value – an action's `\E f \in [S -> T]`,
/// or a ground `[S -> T]` evaluated ahead of time – holds its members as
/// every function value is held: one on `1..n` is a tuple. Built as bare
/// maps, `x' = f` made `x` a value unequal to `<<0, 1>>`, and the ground
/// set in `Typed` did not contain the state's own tuple.
const FUNSET: &str = r"
---- MODULE FunSet ----
EXTENDS Integers
VARIABLE x
Init == x = <<0, 0>>
Next == \E f \in [1..2 -> {0, 1}] : x' = f
Spec == Init /\ [][Next]_x
IsSeq == x \in {<<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}
Typed == x \in [1..2 -> {0, 1}]
====
";

#[test]
fn a_built_set_of_functions_holds_tuples_on_1_to_n() {
    let (v, st) = run(
        FUNSET,
        "SPECIFICATION Spec\nINVARIANT IsSeq\nINVARIANT Typed\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 4, "TLC's count");
}

/// A model, and the module that checks it: the form of mutation testing.
/// `<Model>Checks.tla` extends the model and writes one of its rules
/// wrongly; a `.mutant.cfg` puts that in place of the rule, `Rule <- Mut_Rule`.
const MODEL: &str = r"
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Rule == x < 2 /\ x' = x + 1
Next == Rule \/ (x' = 0)
Inv == x < 3
Spec == Init /\ [][Next]_x
====
";

const CHECKS: &str = r"
---- MODULE MChecks ----
EXTENDS M
Mut_Rule == x' = x + 5
====
";

/// The modules, loaded from a directory of their own.
fn loaded(files: &[(&str, &str)], root: &str) -> LoadedSpec {
    let dir = std::env::temp_dir().join(format!("nixie-tla-replacement-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    for (name, body) in files {
        std::fs::write(dir.join(format!("{name}.tla")), body).expect("a module is written");
    }
    let spec = nixie_tla_syntax::Loader::new()
        .load(&dir.join(format!("{root}.tla")))
        .expect("loads");
    let _ = std::fs::remove_dir_all(&dir);
    spec
}

/// A `.cfg` replacement of a definition reaches the model's own uses of
/// it, in the module that defines it. The definition is read there in that
/// module's table before anything the root rebinds, so a rebinding of the
/// root's name space alone left `Next` calling the rule the configuration
/// replaced – and a mutant of it checked nothing: the unmutated model's
/// states, and no error.
///
/// TLC 2.19: the model alone, 6 states generated, 3 distinct states found,
/// no error; with `Rule <- Mut_Rule`, `Invariant Inv is violated`.
#[test]
fn a_replacement_reaches_the_extended_module_s_own_uses() {
    let model = loaded(&[("M", MODEL)], "M");
    let (v, st) = run_loaded(&model, "SPECIFICATION Spec\nINVARIANTS Inv\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!((st.states, st.generated), (3, 6), "TLC's counts");

    let checks = loaded(&[("M", MODEL), ("MChecks", CHECKS)], "MChecks");
    let (v, st) = run_loaded(
        &checks,
        "CONSTANTS\n    Rule <- Mut_Rule\nSPECIFICATION Spec\nINVARIANTS Inv\n",
    );
    assert!(
        matches!(&v, Verdict::Invariant { name, .. } if name == "Inv"),
        "{v:?}"
    );
    assert_eq!((st.states, st.generated), (2, 2), "the mutated rule's");
}

/// A model with a recursive operator, and the module that checks it.
const RECURSIVE_MODEL: &str = r"
---- MODULE R ----
EXTENDS Naturals
VARIABLES x, h
RECURSIVE Depth(_)
Depth(n) == IF n <= 0 THEN 0 ELSE 1 + Depth(n - 1)
Init == x = 0 /\ h = 0
Next == x < 4 /\ x' = x + 1 /\ h' = Depth(x')
Inv == h = x
Spec == Init /\ [][Next]_<<x, h>>
====
";

const RECURSIVE_CHECKS: &str = r"
---- MODULE RChecks ----
EXTENDS R
Mut_Depth(n) == n + 1
====
";

/// A recursive operator is called, not inlined, when its module is read
/// through a module that extends it.
///
/// A definition of an extended module is lowered in that module's own
/// scope – an instance with no substitution – where a use of a recursive
/// operator was inlined as any definition is, and expanded into itself
/// until the depth limit stopped it: every `<Model>Checks.tla` of a model
/// with a recursive operator was declined as "inlining exceeded the depth
/// limit". The context a module is read in its own scope is marked as
/// such, and there the operator is called as it is at the root, its body
/// lowered once under that scope.
///
/// TLC 2.19: the model, and the module extending it, both reach the
/// deadlock at the top (5 states generated, 5 distinct states found); with
/// `Depth <- Mut_Depth`, `Invariant Inv is violated`.
#[test]
fn a_recursive_operator_is_called_through_an_extending_module_too() {
    let model = loaded(&[("R", RECURSIVE_MODEL)], "R");
    let (v, st) = run_loaded(&model, "SPECIFICATION Spec\nINVARIANTS Inv\n");
    assert!(matches!(v, Verdict::Deadlock { .. }), "{v:?}");
    assert_eq!((st.states, st.generated), (5, 5), "TLC's counts");

    let checks = loaded(
        &[("R", RECURSIVE_MODEL), ("RChecks", RECURSIVE_CHECKS)],
        "RChecks",
    );
    let (v, st) = run_loaded(&checks, "SPECIFICATION Spec\nINVARIANTS Inv\n");
    assert!(matches!(v, Verdict::Deadlock { .. }), "{v:?}");
    assert_eq!(
        (st.states, st.generated),
        (5, 5),
        "as from the model itself"
    );
    let (v, st) = run_loaded(
        &checks,
        "CONSTANTS\n    Depth <- Mut_Depth\nSPECIFICATION Spec\nINVARIANTS Inv\n",
    );
    assert!(
        matches!(&v, Verdict::Invariant { name, .. } if name == "Inv"),
        "{v:?}"
    );
    assert_eq!((st.states, st.generated), (2, 2), "the mutated rule's");
}

/// The checks module's rule is recursive itself, and in place of a rule
/// the model's own `Next` calls. The model is lowered under its own scope,
/// and there the root's recursive operator was met on the ordinary path,
/// which kept a call only outside any instance: inlined, it expanded into
/// itself until the depth limit.
///
/// TLC 2.19: the model and its checks both deadlock at the top (5 states
/// generated, 5 distinct); with `Rule <- Mut_Rule`, `Invariant Inv is
/// violated`.
#[test]
fn a_recursive_rule_of_the_checks_is_called_from_the_model_s_own_next() {
    const RULE: &str = r"
---- MODULE S ----
EXTENDS Naturals
VARIABLES x, h
Rule(n) == n
Init == x = 0 /\ h = 0
Next == x < 4 /\ x' = x + 1 /\ h' = Rule(x')
Inv == h = x
Spec == Init /\ [][Next]_<<x, h>>
====
";
    const CHECKS: &str = r"
---- MODULE SChecks ----
EXTENDS S
RECURSIVE Mut_Up(_)
Mut_Up(n) == IF n <= 0 THEN 0 ELSE 2 + Mut_Up(n - 2)
Mut_Rule(n) == Mut_Up(n)
====
";
    let checks = loaded(&[("S", RULE), ("SChecks", CHECKS)], "SChecks");
    let (v, st) = run_loaded(&checks, "SPECIFICATION Spec\nINVARIANTS Inv\n");
    assert!(matches!(v, Verdict::Deadlock { .. }), "{v:?}");
    assert_eq!((st.states, st.generated), (5, 5), "TLC's counts");
    let (v, st) = run_loaded(
        &checks,
        "CONSTANTS\n    Rule <- Mut_Rule\nSPECIFICATION Spec\nINVARIANTS Inv\n",
    );
    assert!(
        matches!(&v, Verdict::Invariant { name, .. } if name == "Inv"),
        "{v:?}"
    );
    assert_eq!((st.states, st.generated), (2, 2), "the mutated rule's");
}

/// A set map whose element expression holds a membership of its own.
const MAPPED: &str = r#"
---- MODULE Mapped ----
EXTENDS Naturals
VARIABLES n
Chosen == {1}
M == {IF x \in Chosen THEN 10 ELSE x * 2 : x \in {1, 2, 3}}
U == UNION {IF x \in Chosen THEN {10} ELSE {x * 2} : x \in {1, 2, 3}}
W == {d \in U : d > 3}
Init == n = 0
Next == n < 5 /\ n' = n + 1
Spec == Init /\ [][Next]_n
Sum == M = {10, 4, 6} /\ U = {10, 4, 6} /\ W = {10, 4, 6}
====
"#;

/// TLC 2.19: 6 states generated, 6 distinct states found, depth 6, no
/// error. The module was refused before: "expected an identifier, found
/// `IF`" – the `\in` of the map's element read as a filter's.
#[test]
fn a_map_whose_element_holds_a_membership_is_a_map() {
    let (v, stats) = run(
        MAPPED,
        "SPECIFICATION Spec\nINVARIANT Sum\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!((stats.states, stats.generated, stats.depth), (6, 6, 6));
}

/// A counter that stops at 5, with properties that are conjunctions of
/// quantified leads-to – two quantifiers of three instances each, two
/// temporal nodes per instance.
const LEADS: &str = r#"
---- MODULE Leads ----
EXTENDS Naturals
VARIABLES n, up
CONSTANTS Max
Open(c) == c >= 1
vars == <<n, up>>
Init == n = 0 /\ up = TRUE
Next == \/ (n < 5 /\ n' = n + 1 /\ up' = up)
        \/ (n = 5 /\ UNCHANGED <<n, up>>)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
D == /\ \A p \in 1..Max : [](n >= p => <>(n >= p + 1 \/ ~up))
     /\ \A p \in 1..Max : [](Open(p) => <>(n >= p + 1 \/ ~up))
\* One conjunct violated: at `n = 5`, forever, `n = 6` never comes.
E == /\ \A p \in 1..Max : [](n >= p => <>(n >= p + 1 \/ ~up))
     /\ \A p \in 1..Max : [](n = 5 => <>(n = 6))
\* A fair step that reads a successor variable before assigning it.
Bad == n' = up' /\ up' = 1
Taut == up \/ ~up
BadSpec == Init /\ [][Next]_vars /\ WF_vars(Bad)
A == \A p \in 1..Max : [](n >= p => <>(n >= p + 1 \/ ~up))
====
"#;

/// TLC 2.19: 7 states generated, 6 distinct states found, depth 6; `D`
/// holds, and `E` is violated by the behaviour `0, 1, 2, 3, 4, 5`.
///
/// A property that is a conjunction is searched for one conjunct at a
/// time: a conjunction is violated where one of its conjuncts is, and the
/// product graph of a conjunct is the smaller for it. `D` has twelve
/// temporal nodes, past the ten the search is built for taken together;
/// its conjuncts have two each. And a quantified temporal formula under a
/// conjunction is temporal by its body: read as state-level, the
/// conjunction was lowered whole as a state formula, and met the `<>`.
#[test]
fn a_conjunction_of_leads_to_is_searched_conjunct_by_conjunct() {
    let (v, stats) = run(LEADS, "SPECIFICATION Spec\nPROPERTY D\nCONSTANTS Max = 3\n");
    assert!(
        matches!(&v, Verdict::NoError { proved } if proved == &["D".to_string()]),
        "{v:?}"
    );
    assert_eq!((stats.states, stats.generated, stats.depth), (6, 7, 6));

    let (v, _) = run(LEADS, "SPECIFICATION Spec\nPROPERTY E\nCONSTANTS Max = 3\n");
    let Verdict::Property {
        name,
        trace,
        cycle_at,
    } = v
    else {
        panic!("the second conjunct is violated at 5: {v:?}");
    };
    assert_eq!(name, "E");
    assert_eq!(cycle_at, 5, "{trace}");
    assert_eq!(
        trace.states[cycle_at][&nixie_tla::Name::from("n")].to_string(),
        "5"
    );
}

/// A record changed through `EXCEPT`s: clauses together, a field read from
/// another, one clause alone, and clauses that change nothing.
const REC: &str = r#"
---- MODULE Rec ----
EXTENDS Naturals
VARIABLES r
Init == r = [a |-> 0, b |-> 0, c |-> 0]
Next == \/ r' = [r EXCEPT !.a = @ + 1, !.b = @ + 2]
        \/ r' = [r EXCEPT !.c = r.a + r.b]
        \/ r' = [r EXCEPT !.a = 0]
        \/ (r.c > 1 /\ r' = [r EXCEPT !.c = @, !.b = @] /\ r' # r)
Spec == Init /\ [][Next]_r
Sum == r.a + r.b + r.c <= 3
Sum9 == r.a + r.b + r.c <= 9
Same == [r EXCEPT !.a = @] = r
====
"#;

/// TLC 2.19: `Sum` is violated, 5 states generated, 3 distinct states
/// found, depth 2; `Sum9`, 9 generated, 7 distinct, depth 3. An `EXCEPT` on
/// a shared record is an overlay of it, read as the record it stands for.
#[test]
fn a_record_changed_through_excepts_is_explored_as_tlc_explores_it() {
    let (v, stats) = run(REC, "SPECIFICATION Spec\nINVARIANT Sum\nINVARIANT Same\n");
    assert!(
        matches!(v, Verdict::Invariant { ref name, .. } if name == "Sum"),
        "{v:?}"
    );
    assert_eq!((stats.states, stats.generated, stats.depth), (3, 5, 2));
    let (v, stats) = run(REC, "SPECIFICATION Spec\nINVARIANT Sum9\nINVARIANT Same\n");
    assert!(
        matches!(v, Verdict::Invariant { ref name, .. } if name == "Sum9"),
        "{v:?}"
    );
    assert_eq!((stats.states, stats.generated, stats.depth), (7, 9, 3));
}

/// A variable of an instantiated module that the instance substitutes is
/// no variable of the specification's state. `Inner` declares `able`;
/// `I` substitutes it with a constant, so no lowered term of `Outer` names
/// it free, and `Init` assigns nothing to it. Collected from every module
/// of the spec, the search asked every action to determine it and stopped
/// at `Init` with `able'` undetermined: `Product`'s `ThroughMutex`, which
/// substitutes Traps' `able` with a constant function, and `Hosted`, with
/// Inputs' `fresh`. The state variables are the root module's and its
/// `EXTENDS` closure's, as TLC's and Apalache's are.
#[test]
fn a_substituted_variable_of_an_instance_is_no_state_variable() {
    let spec = loaded(
        &[
            (
                "Inner",
                r"
---- MODULE Inner ----
EXTENDS Integers
VARIABLE x, able
Init == x = 0 /\ able = 1
Next == x' = x + 1 /\ UNCHANGED able
Bounded == x < 3
Spec == Init /\ [][Next]_<<x, able>>
====
",
            ),
            (
                "Outer",
                r"
---- MODULE Outer ----
VARIABLE x
I == INSTANCE Inner WITH x <- x, able <- 1
Init == I!Init
Next == I!Next
Spec == Init /\ [][Next]_x
Bounded == I!Bounded
====
",
            ),
        ],
        "Outer",
    );
    let (v, st) = run_loaded(&spec, "SPECIFICATION Spec\nINVARIANT Bounded\n");
    let Verdict::Invariant { name, trace } = v else {
        panic!("expected `Bounded` violated at 3, got {v:?}");
    };
    assert_eq!(name, "Bounded");
    assert_eq!(st.states, 4, "0, 1, 2, 3");
    assert_eq!(
        trace
            .states
            .last()
            .map(|s| s[&nixie_tla::Name::from("x")].to_string())
            .as_deref(),
        Some("3")
    );
    // The state is the root's variable alone: `able` is not in it.
    assert_eq!(
        trace.states.last().map(|s| s.len()),
        Some(1),
        "{:?}",
        trace.states.last()
    );
}

/// `ENABLED A` asks whether a state `t` has `A(s, t)`: a variable `A`
/// leaves free takes any value in one. `HubStep` on its own assigns the
/// hub's variable and not the part's, and `Product`'s `HubIsNeverRefused`
/// asks `ENABLED K!Spawn => ENABLED Plain(K!Spawn)` of the hub's action by
/// itself, as TLC reads it. Requiring the witness to assign every variable,
/// the oracle stopped with `b_got'` undetermined at the initial state.
#[test]
fn an_enabled_action_need_not_assign_every_variable() {
    let src = r"
---- MODULE Hub ----
EXTENDS Integers
VARIABLE hub, part
Init == hub = 0 /\ part = 0
HubStep == hub < 2 /\ hub' = hub + 1
Next == HubStep /\ UNCHANGED part
Spec == Init /\ [][Next]_<<hub, part>>
NeverRefused == ENABLED HubStep => ENABLED (HubStep /\ UNCHANGED part)
AlwaysCanStep == ENABLED HubStep
====
";
    // No deadlock: the hub rests at 2, which the configuration says not to
    // count.
    let (v, st) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT NeverRefused\nCHECK_DEADLOCK FALSE\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 3, "0, 1, 2");
    let (v, _) = run(
        src,
        "SPECIFICATION Spec\nINVARIANT AlwaysCanStep\nCHECK_DEADLOCK FALSE\n",
    );
    let Verdict::Invariant { name, trace } = v else {
        panic!("expected `AlwaysCanStep` violated at 2, got {v:?}");
    };
    assert_eq!(name, "AlwaysCanStep");
    assert_eq!(
        trace
            .states
            .last()
            .map(|s| s[&nixie_tla::Name::from("hub")].to_string())
            .as_deref(),
        Some("2")
    );
}

/// A temporal property reached through an instance – `Runs == I!Runs`, the
/// shape of `Hosted`'s seven configurations – is the instantiated module's
/// `[]`/`<>` under the substitution, checked on the specification's own
/// behaviours. The level report of the instantiating module reads `Runs` as
/// constant-level, and the ordinary lowering met `Inputs`' `<>` and refused
/// it; `Product`'s `HubSteps`, a conjunction of instanced `[][…]._vars`,
/// met the subscripted action.
#[test]
fn a_temporal_property_through_an_instance_is_the_members_under_the_substitution() {
    let spec = loaded(
        &[
            (
                "Inputs",
                r"
---- MODULE Inputs ----
EXTENDS Integers
VARIABLE th
CONSTANT N
Init == th = 0
Next == th' = IF th < N THEN th + 1 ELSE th
Runs == [](th < N => <>(th = N))
NeverRuns == [](th = N => <>(th < N))
Steps == Init /\ [][UNCHANGED th \/ Next]_th
====
",
            ),
            (
                "Hosted",
                r"
---- MODULE Hosted ----
VARIABLE k_th, other
CONSTANT M
I == INSTANCE Inputs WITH th <- k_th, N <- M
vars == <<k_th, other>>
Init == I!Init /\ other = 0
Next == I!Next /\ UNCHANGED other
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Runs == I!Runs
Never == I!NeverRuns
Refined == I!Steps
====
",
            ),
        ],
        "Hosted",
    );
    let (v, st) = run_loaded(
        &spec,
        "CONSTANT M = 2\nSPECIFICATION Spec\nPROPERTIES Runs Refined\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(st.states, 3, "0, 1, 2");
    let (v, _) = run_loaded(
        &spec,
        "CONSTANT M = 2\nSPECIFICATION Spec\nPROPERTIES Never\n",
    );
    assert!(
        matches!(v, Verdict::Property { ref name, .. } if name == "Never"),
        "{v:?}"
    );
}

/// A guard of the specification's fairness that the configuration replaces
/// is read as replaced, as the lowering has it. `BuiltServices` writes
/// `RestartIsOwed => WF_vars(Restart)` with `RestartIsOwed == Returns`, and
/// its `NoRestart` mutant puts `FALSE` in the guard's place: the fairness
/// guarded is then none, and `EveryTriggerAnswered` breaks. Read as the
/// module's own definition (`Returns`, which the configuration sets), the
/// guard held, the restart was assumed, and the broken property was proved.
#[test]
fn a_guard_the_configuration_replaces_is_read_as_replaced() {
    let src = r"
---- MODULE Owed ----
EXTENDS Integers
VARIABLE x
CONSTANTS Returns
Owed == Returns
Mut_NotOwed == FALSE
Init == x = 0
Step == x < 2 /\ x' = x + 1
Restart == x > 0 /\ x' = 0
Next == \/ Step \/ Restart
vars == <<x>>
Spec == Init /\ [][Next]_vars /\ (Owed => WF_vars(Restart))
Answered == [](x = 1 => <>(x = 0))
====
";
    // Owed, as the configuration sets it: the restart is fair, and every
    // step to 1 is answered by a return to 0.
    let (v, _) = run(
        src,
        "CONSTANT Returns = TRUE\nSPECIFICATION Spec\nPROPERTIES Answered\n",
    );
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    // Replaced: nothing is owed, no restart is fair, and a behaviour that
    // steps forever is the lasso that breaks the property.
    let (v, _) = run(
        src,
        "CONSTANT Returns = TRUE\nCONSTANT Owed <- Mut_NotOwed\nSPECIFICATION Spec\nPROPERTIES Answered\n",
    );
    assert!(
        matches!(v, Verdict::Property { ref name, .. } if name == "Answered"),
        "{v:?}"
    );
}
