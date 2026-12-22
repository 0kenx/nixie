//! Unbounded liveness by a ranking function (issue #29, step 6): the
//! progress rule for `p ~> q` under a fairness assumption, each condition
//! proved by `nixie-spacer`, the function searched over a linear family.
//!
//! A model whose state space is **not** finite is the point: the explicit
//! proof of issue #48 ends at its budget on every one of these.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SpecRoles};
use nixie_tla_check::temporal::Stuttering;

use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// A counter to an unpinned bound: `N` is any natural, so the reachable
/// states are every `x ≤ N` for every `N` – infinitely many.
const COUNTER: &str = r"
---- MODULE Counter ----
EXTENDS Naturals
CONSTANT N
ASSUME N >= 0
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
NoFair == Init /\ [][Next]_x
Reaches == [](x < N => <> (x = N))
AlwaysReaches == []<>(x = N)
NeverBack == [](x < N => <> (x = 0))
PlainArrive == <>(x = N)
====
";

/// A set that shrinks by one member per step until it is empty.
const SHRINK: &str = r"
---- MODULE Shrink ----
VARIABLE todo
Init == todo = {1, 2, 3}
Next == (\E t \in todo : todo' = todo \ {t}) \/ (todo = {} /\ todo' = todo)
Spec == Init /\ [][Next]_todo /\ WF_todo(Next)
Empties == []<>(todo = {})
====
";

/// Prove `prop` of `src` by a ranking function, under the `SPECIFICATION`
/// its configuration names.
fn prove(src: &str, cfg: &str, prop: &str) -> Result<(Outcome, Bmc), String> {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let form =
        nixie_tla_syntax::safety_form(&spec, module, &nixie_tla_syntax::check_spec(&spec), name)
            .expect("decomposes");
    let roles = SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: std::slice::from_ref(&prop),
        constraints: &[],
        subscript: form
            .subscript
            .map(|expr| nixie_tla_syntax::RoleSource::Expr {
                expr,
                home: form.home(),
                // Read through the instance the roles are, when they are.
                through: form.through().to_vec(),
            }),
    };
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal_spec(
        &spec,
        module,
        roles,
        prop,
        &form.fairness,
        &config,
        Stuttering::Allowed,
        &mut tm,
    )
    .map_err(|e| format!("prepares: {e}"))?;
    bmc.set_check_deadlocks(false);
    let outcome = bmc
        .prove_progress(&mut tm)
        .map_err(|e| format!("proves: {e}"))?;
    Ok((outcome, bmc))
}

fn outcome(src: &str, cfg: &str, prop: &str) -> Outcome {
    prove(src, cfg, prop).unwrap_or_else(|e| panic!("{e}")).0
}

/// The progress rule's textbook case: `x < N ~> x = N` under `WF_x(Next)`
/// over an unpinned `N`, proved by `N - x`. The explicit proof cannot
/// (the state space is infinite); this one never enumerates a state.
#[test]
fn a_counter_is_proved_by_its_bound_minus_its_value() {
    let (found, bmc) = prove(COUNTER, "SPECIFICATION Spec\n", "Reaches").expect("proves");
    let Outcome::ProvedByRanking { function, fairness } = &found else {
        panic!("expected a proof by a ranking function, got {found:?}");
    };
    assert_eq!(function, "N - x", "{found:?}");
    assert!(
        fairness.contains("WF") && fairness.contains("Next"),
        "the fairness the proof rests on is named: {fairness}"
    );
    assert!(bmc.counterexample().is_none());
    assert_eq!(bmc.verification(), None);
}

/// `TRUE ~> q` is `[]<>q` in the rule's shape, and `<>q` is the same
/// reachability claim: both proved by the same function.
#[test]
fn always_reaches_and_eventually_are_the_same_claim() {
    for prop in ["AlwaysReaches", "PlainArrive"] {
        let found = outcome(COUNTER, "SPECIFICATION Spec\n", prop);
        let Outcome::ProvedByRanking { function, .. } = found else {
            panic!("{prop}: expected a proof by a ranking function, got {found:?}");
        };
        assert_eq!(function, "N - x");
    }
}

/// Without a fairness assumption there is nothing to prove with: a
/// behaviour may stutter in `x = 0` forever. `Unknown`, naming the reason,
/// never a proof – and never a silent bounded check.
#[test]
fn without_fairness_the_proof_has_nothing_to_work_with() {
    let found = outcome(COUNTER, "SPECIFICATION NoFair\n", "Reaches");
    let Outcome::Unknown(why) = &found else {
        panic!("expected Unknown, got {found:?}");
    };
    assert!(
        why.contains("the proof needs a fairness assumption"),
        "{why}"
    );
}

/// A counter with no bound rises forever; `[]<>(x = 0)` is false under any
/// fairness, and the rule sees it: the action is enabled wherever the
/// property is pending and keeps it pending, so only a ranking function is
/// missing – and none exists, since every quantity the model has only
/// grows. `Unknown`, with the candidates counted and the last refutation.
#[test]
fn a_false_property_refutes_every_candidate() {
    let src = r"
---- MODULE Up ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Again == []<>(x = 0)
====
";
    let found = outcome(src, "SPECIFICATION Spec\n", "Again");
    let Outcome::Unknown(why) = &found else {
        panic!("expected Unknown, got {found:?}");
    };
    assert!(
        why.contains("none of the") && why.contains("ranking function(s) tried satisfies"),
        "{why}"
    );
}

/// A `p` that a helpful step leaves is outside the rule's simplest form:
/// `[](x < N => <> (x = 0))` has `p = x < N`, and the step from `N - 1`
/// exits `p` without reaching `q`. The condition is refuted, and the proof
/// says which – never a proof, and never a guess at a stronger `p`.
#[test]
fn an_unstable_pending_condition_is_named() {
    let found = outcome(COUNTER, "SPECIFICATION Spec\n", "NeverBack");
    let Outcome::Unknown(why) = &found else {
        panic!("expected Unknown, got {found:?}");
    };
    assert!(
        why.contains("a helpful step leaves the property neither pending nor satisfied"),
        "{why}"
    );
}

/// A property outside the rule's shape is declined by name.
#[test]
fn a_property_outside_the_shape_is_declined() {
    let src = r"
---- MODULE Box ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Stays == []<>(x >= 0) /\ ~[](x = 1 => <> (x = 2))
====
";
    let found = outcome(src, "SPECIFICATION Spec\n", "Stays");
    let Outcome::Unknown(why) = &found else {
        panic!("expected Unknown, got {found:?}");
    };
    assert!(why.contains("a ranking-function proof is for"), "{why}");
}

/// A set that shrinks by a member per step: the rule's conditions are all
/// stated – the frame's containment as a condition of every reachable
/// state, the action's enabledness without a quantifier (the one-point rule
/// over the frame's candidates) – and the proof stops at the action's own
/// witness. `\E t \in todo` is one chosen `t` per step, a name the
/// transition rule has no term for one transition later. `Unknown`, with
/// the name: honest, and a measurement of where the rule stops – not a
/// soundness question.
///
/// It used to stop a condition earlier, at the frame: `todo ⊆ {1, 2, 3}`
/// kept through `set.minus` was undecided, because a subset denied the
/// other way round from an equality of the same pair (`{1, 2, 3} = todo`
/// beside `~(todo ⊆ {1, 2, 3})`) was owed no element (found beside issue
/// #194). The containment is proved now, and must never be *refuted*: the
/// set never leaves its frame.
#[test]
fn a_shrinking_set_is_refused_at_the_witness_of_its_action() {
    let found = outcome(SHRINK, "SPECIFICATION Spec\n", "Empties");
    let Outcome::Unknown(why) = &found else {
        panic!("expected Unknown, got {found:?}");
    };
    assert!(why.contains("has no term one transition later"), "{why}");
    assert!(!why.contains("its frame"), "{why}");
}
