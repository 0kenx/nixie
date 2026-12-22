//! Unbounded liveness for a finite-state model (issue #48): the proof and
//! the counterexample it finds, through an explicit state graph.
//!
//! The issue's acceptance: a finite-state response property **proved** under
//! its stated fairness assumptions; a variant with a reachable fair loop
//! that **violates** the property, its witness checked against the
//! configured transition and fairness semantics; a proof result distinct
//! from bounded success and `Unknown`; and a timeout or incomplete search
//! yielding `Unknown`.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, ProductStats, SpecRoles, Verification};
use nixie_tla_check::temporal::Stuttering;

use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// Two processes elect themselves, one per step; a step that does nothing
/// is always there. Under `\A self \in Node : WF_chosen(Step(self))` a
/// behaviour that stops with a process still to elect is unfair, so every
/// behaviour elects both; without the assumption the behaviour that stutters
/// in the first state is a counterexample.
const ELECT: &str = r"
---- MODULE Elect ----
VARIABLE chosen
Init == chosen = {}
Step(self) == self \notin chosen /\ chosen' = chosen \cup {self}
Next == (\E self \in Node : Step(self)) \/ (chosen' = chosen)
Spec == Init /\ [][Next]_chosen /\ \A self \in Node : WF_chosen(Step(self))
NoFair == Init /\ [][Next]_chosen
AllDone == <>(chosen = Node)
NoStutter == [](chosen # {})
====
";

const NODE: &str = "CONSTANT Node = {n1, n2}\n";

/// A two-state cycle with nothing to choose: the toggle.
const TOGGLE: &str = r"
---- MODULE Toggle ----
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
NeverTwo == [](x < 2)
AlwaysZero == [](x = 0)
IsZero == x = 0
IsOne == x = 1
EventuallyTwo == <>(x = 2)
AlwaysEventuallyOne == []<>(x = 1)
====
";

/// `Step` is enabled at `x = 0` only and settles `x` at 1; at 1 the state
/// may stay. Under `SF_x(Step)` the only fair cycles are the ones that stay
/// at 1: a cycle through `x = 0` enables the step and never takes it. The
/// search finds that by **removing** the enabling state from the graph and
/// looking for a cycle in what is left – the strong-fairness restriction.
const SETTLE: &str = r"
---- MODULE Settle ----
VARIABLE x
Init == x = 0
Step == x = 0 /\ x' = 1
Next == Step \/ (x = 1 /\ x' = x)
StrongSpec == Init /\ [][Next]_x /\ SF_x(Step)
Plain == Init /\ [][Next]_x
StaysOne == <>[](x = 1)
====
";

/// Prove `prop` of `src` under the `SPECIFICATION` its `.cfg` names.
fn prove(src: &str, cfg: &str, prop: &str, max_states: usize) -> Result<(Outcome, Bmc), String> {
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
        .prove(max_states, &mut tm)
        .map_err(|e| format!("proves: {e}"))?;
    Ok((outcome, bmc))
}

fn outcome(src: &str, cfg: &str, prop: &str) -> Outcome {
    prove(src, cfg, prop, 10_000)
        .unwrap_or_else(|e| panic!("{e}"))
        .0
}

/// The issue's first acceptance: a finite-state response property proved
/// under its stated fairness assumptions. Four states, and the proof says
/// so.
#[test]
fn a_response_property_is_proved_under_its_fairness() {
    let (found, bmc) = prove(
        ELECT,
        &format!("{NODE}SPECIFICATION Spec\n"),
        "AllDone",
        10_000,
    )
    .expect("proves");
    assert_eq!(found, Outcome::Proved { states: 4 }, "{found:?}");
    // No counterexample was kept, and none was fabricated.
    assert!(bmc.counterexample().is_none());
    assert_eq!(bmc.verification(), None);
}

/// The issue's second acceptance: a variant with a reachable fair loop that
/// violates the property. Without the fairness assumption the stuttering
/// loop is fair (nothing is assumed), and it is found and replayed.
#[test]
fn a_fair_violating_loop_is_found_and_replayed() {
    let (found, bmc) = prove(
        ELECT,
        &format!("{NODE}SPECIFICATION NoFair\n"),
        "AllDone",
        10_000,
    )
    .expect("proves");
    // The stuttering loop in the first state: one position, the cycle
    // closing on itself.
    assert_eq!(found, Outcome::Violation { step: 0 });
    assert_eq!(bmc.loop_start(), Some(0));
    assert_eq!(bmc.loop_stutters(), Some(1));
    assert_eq!(bmc.verification(), Some(&Verification::Replayed));
    assert_eq!(bmc.violated_invariants(), &["AllDone".to_string()]);
    let itf = bmc.counterexample_itf("Elect").expect("ITF");
    assert_eq!(itf["loop"], serde_json::json!(0), "{itf}");
    assert_eq!(itf["states"].as_array().expect("states").len(), 1, "{itf}");
}

/// Under the fairness assumption the property that the stuttering behaviour
/// satisfies is **not** proved by it: `[](chosen # {})` is false in the
/// first state of every behaviour.
#[test]
fn a_property_false_at_the_first_state_is_violated_under_fairness() {
    let (found, bmc) = prove(
        ELECT,
        &format!("{NODE}SPECIFICATION Spec\n"),
        "NoStutter",
        10_000,
    )
    .expect("proves");
    // Two steps: elect one, elect the other, and the loop stays in the state
    // where both are elected – the only fair place to stutter.
    assert_eq!(found, Outcome::Violation { step: 2 });
    let trace = bmc.counterexample().expect("a trace");
    assert_eq!(trace.states.len(), 3);
    let last = trace.states.len() - 1;
    assert_eq!(bmc.loop_start(), Some(last));
    assert_eq!(
        trace.states[last].get(&nixie_tla::Name::from("chosen")),
        Some(&nixie_tla::Value::set([
            nixie_tla::Value::str("ModelValue_n1"),
            nixie_tla::Value::str("ModelValue_n2"),
        ])),
        "{:?}",
        trace.states[1]
    );
}

/// A proof needs no fairness when every behaviour satisfies the property,
/// stuttering included: the toggle never reaches 2. And a state predicate
/// as the property is read at the first state.
#[test]
fn a_box_over_a_two_state_cycle_is_proved() {
    assert_eq!(
        outcome(TOGGLE, "SPECIFICATION Spec\n", "NeverTwo"),
        Outcome::Proved { states: 2 }
    );
    // The stuttering loop in the first state: one position, the cycle
    // closing on itself (the bounded checker writes it as two states, the
    // second the loop's).
    assert_eq!(
        outcome(TOGGLE, "SPECIFICATION Spec\n", "EventuallyTwo"),
        Outcome::Violation { step: 0 }
    );
    // ... and `[](x = 0)` by the stutter in `x = 1`, one step in: the
    // stuttering loop at `x = 0` satisfies it.
    assert_eq!(
        outcome(TOGGLE, "SPECIFICATION Spec\n", "AlwaysZero"),
        Outcome::Violation { step: 1 }
    );
    assert_eq!(
        outcome(TOGGLE, "SPECIFICATION Spec\n", "IsZero"),
        Outcome::Proved { states: 2 }
    );
    assert_eq!(
        outcome(TOGGLE, "SPECIFICATION Spec\n", "IsOne"),
        Outcome::Violation { step: 0 }
    );
}

/// The canonical-fixpoint machinery: `[]<>(x = 1)` needs the cycle to visit
/// `x = 1`. The toggle's two-cycle does – and its stuttering loop in the
/// first state does not, so without a fairness assumption the property is
/// violated, by that one.
#[test]
fn a_box_diamond_is_violated_by_the_loop_that_never_visits_it() {
    let (found, bmc) =
        prove(TOGGLE, "SPECIFICATION Spec\n", "AlwaysEventuallyOne", 100).expect("proves");
    assert_eq!(found, Outcome::Violation { step: 0 });
    assert_eq!(bmc.loop_start(), Some(0));
    assert_eq!(bmc.loop_stutters(), Some(1));
    // With the toggle fair, the stuttering loops are unfair and the
    // two-cycle is the only fair one.
    let src = TOGGLE.replace(
        "Spec == Init /\\ [][Next]_x\n",
        "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n",
    );
    assert_eq!(
        outcome(&src, "SPECIFICATION Spec\n", "AlwaysEventuallyOne"),
        Outcome::Proved { states: 2 }
    );
}

/// Strong fairness: the only fair cycles stay at 1, and `<>[](x = 1)` holds
/// of them – proved. The strong-fairness restriction is what makes the
/// proof: without it the stuttering loop at 0 violates the property.
#[test]
fn strong_fairness_restricts_the_cycles_a_proof_searches() {
    assert_eq!(
        outcome(SETTLE, "SPECIFICATION StrongSpec\n", "StaysOne"),
        Outcome::Proved { states: 2 }
    );
    // Without the assumption the stuttering loop at 0 is a behaviour.
    assert_eq!(
        outcome(SETTLE, "SPECIFICATION Plain\n", "StaysOne"),
        Outcome::Violation { step: 0 }
    );
}

/// The budget: a state space past it is `Unknown`, naming the count – never
/// a proof.
#[test]
fn a_state_space_past_the_budget_is_unknown() {
    let (found, _) =
        prove(ELECT, &format!("{NODE}SPECIFICATION Spec\n"), "AllDone", 2).expect("proves");
    let Outcome::Unknown(why) = &found else {
        panic!("a budget of 2 states cannot prove a 4-state model: {found:?}");
    };
    assert!(why.contains("budget of 2 state(s)"), "{why}");
}

/// A large finite state space past the budget is `Unknown`, naming the
/// count – never a proof; and a variable the encoding cannot read at all is
/// a set-up error, as it is for a bounded check.
#[test]
fn a_state_space_past_the_budget_is_unknown_and_an_unreadable_one_is_a_setup_error() {
    let src = r"
---- MODULE Wide ----
CONSTANT M
VARIABLE x, y
Init == x = 0 /\ y \in 0..M
Next == x' = x + 1 /\ y' = y
Spec == Init /\ [][Next]_x
NeverTwo == [](x # 2)
====
";
    // Twenty-one initial states; a budget of five is exceeded by the sixth.
    let (found, _) =
        prove(src, "CONSTANT M = 20\nSPECIFICATION Spec\n", "NeverTwo", 5).expect("proves");
    let Outcome::Unknown(why) = &found else {
        panic!("a budget of 5 states cannot prove a 21-state model: {found:?}");
    };
    assert!(why.contains("budget of 5 state(s)"), "{why}");

    // A variable the encoder has no sort for is not a temporal question.
    let src = r"
---- MODULE Free ----
VARIABLE x, y
Init == x = 0 /\ y \in Nat
Next == x' = x + 1
Spec == Init /\ [][Next]_x
NeverTwo == [](x # 2)
====
";
    // A variable the encoder has no sort for is not a temporal question
    // either: a set-up error, as it is for a bounded check – or, if the
    // encoding admits it, `Unknown` naming the variable. Never a proof.
    match prove(src, "SPECIFICATION Spec\n", "NeverTwo", 50) {
        Err(err) => assert!(err.contains("proves:") && err.contains("`y"), "{err}"),
        Ok((Outcome::Unknown(why), _)) => assert!(why.contains("`y"), "{why}"),
        Ok((other, _)) => panic!("an unbounded variable is not a finite model: {other:?}"),
    }
}

/// The bounded answer keeps its meaning beside the proof: on the same
/// checker a bounded search says "within k", the proof says "every
/// behaviour".
#[test]
fn the_bounded_answer_is_not_the_proof() {
    let (bounded, bmc) = {
        let (o, b) = prove(
            ELECT,
            &format!("{NODE}SPECIFICATION Spec\n"),
            "AllDone",
            10_000,
        )
        .expect("proves");
        (o, b)
    };
    assert_eq!(bounded, Outcome::Proved { states: 4 });
    let _ = bmc;
    // A fresh checker, the bounded question.
    let parsed = nixie_tla_syntax::parse_file(ELECT).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let cfg = format!("{NODE}SPECIFICATION Spec\n");
    let config = nixie_tla_syntax::parse_config(&cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let form =
        nixie_tla_syntax::safety_form(&spec, module, &nixie_tla_syntax::check_spec(&spec), name)
            .expect("decomposes");
    let roles = SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: &["AllDone"],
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
        "AllDone",
        &form.fairness,
        &config,
        Stuttering::Allowed,
        &mut tm,
    )
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    assert_eq!(
        bmc.check(3, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(3)
    );
}

/// Without the stuttering step the proof is about Apalache's behaviours:
/// the toggle still never reaches 2, and the count is the same.
#[test]
fn the_proof_without_the_stuttering_step() {
    let parsed = nixie_tla_syntax::parse_file(TOGGLE).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal(
        &spec,
        module,
        "Init",
        "Next",
        "NeverTwo",
        &nixie_tla_syntax::TlcConfig::default(),
        Stuttering::Excluded,
        &mut tm,
    )
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    assert_eq!(
        bmc.prove(100, &mut tm).expect("proves"),
        Outcome::Proved { states: 2 }
    );
}

/// A token over `NPOS` positions whose `Bad` leaf cannot be evaluated (the
/// cardinality of `Int`; a membership in a record set over `Int` is decided
/// structurally now, and no longer serves), behind a disjunction only the
/// last position's steps need: `<>~AtEnd` is true at every other position
/// under every assignment of next values, so the tableau's short circuit
/// never demands `Bad` there.  The product builder computes a row once per
/// distinct observation of the property (issue #119), asking each edge only
/// for the leaves a reference edge's construction demanded: a leaf no walk
/// reaches is never asked for, one a walk reaches fails as before – at the
/// same edge, with the same message, whichever edge is probed first – and
/// two edges that observe the state alike but the action differently keep
/// rows of their own.
const UNTAKEN: &str = r#"
----- MODULE Untaken ----
EXTENDS Integers, FiniteSets
VARIABLE token
Init == token = [pos |-> START_POS, q |-> 0, color |-> "w"]
Next == token' = [token EXCEPT !.pos = (@ + 1) % NPOS]
Spec == Init /\ [][Next]_token
Bad == token.q < Cardinality(Int)
AtEnd == token.pos = 2
Moves == token.pos' # token.pos
Good == [](IF AtEnd THEN Bad ELSE TRUE)
GoodOrMoves == [](IF AtEnd THEN Bad ELSE Moves)
Guarded == []((<>~AtEnd) \/ Bad)
====
"#;

fn untaken(start: usize, modulo: usize, prop: &str) -> Result<(Outcome, Bmc), String> {
    let src = UNTAKEN
        .replace("START_POS", &start.to_string())
        .replace("NPOS", &modulo.to_string());
    prove(&src, "SPECIFICATION Spec\n", prop, 10_000)
}

/// Two positions, each with its step and its stuttering step: four edges,
/// one observation of `Guarded` (the end is never at hand), so one row
/// serves all four – one leaf evaluation per edge, one row's walks – the
/// leaf behind the disjunction is never asked for, and the proof is
/// decided.
#[test]
fn a_leaf_no_walk_reaches_is_never_asked_for() {
    let (found, bmc) = untaken(0, 2, "Guarded").expect("proves");
    assert_eq!(found, Outcome::Proved { states: 2 });
    assert_eq!(
        bmc.product_stats(),
        Some(ProductStats {
            edges: 4,
            nodes: 2,
            rows: 16,
            distinct: 1,
            leaf_evals: 4,
            walks: 12,
        }),
        "one row for the four edges: 4 next values × (2 operands and the root)"
    );
}

/// An edge takes the branch: its leaf fails, with the walk's message,
/// whether that edge is the first the builder meets or a later one whose
/// probe has to ask for the leaf.  `Good` fails through the evaluator's
/// own `IF`; `Guarded`, through the tableau's disjunction.
#[test]
fn a_leaf_a_walk_reaches_fails_with_the_walks_message() {
    let why = |r: Result<(Outcome, Bmc), String>| match r.expect("proves").0 {
        Outcome::Unknown(why) => why,
        other => panic!("expected Unknown, got {other:?}"),
    };
    for prop in ["Good", "Guarded"] {
        let first = why(untaken(2, 3, prop));
        assert!(
            first.starts_with("a leaf could not be evaluated:"),
            "{prop}: the leaf behind the taken branch: {first}"
        );
        // The end position is reached from 1: the edges before it answered
        // alike, and the probing edge's own walk asks for the leaf and fails.
        let later = why(untaken(1, 3, prop));
        assert_eq!(first, later, "{prop}: the same leaf, the same message");
    }
}

/// Action leaves are per edge: the step that stays and the step that moves
/// observe the state alike (`AtEnd` false) and the action differently, and
/// the row of one never answers for the other.
#[test]
fn action_leaves_tell_the_staying_step_from_the_moving_one() {
    let (found, bmc) = untaken(0, 2, "GoodOrMoves").expect("proves");
    // The stuttering loop in the first position never moves: the property
    // is violated there.  The search does not assemble that one-position
    // cycle today (`Unknown`, "a cycle with one position needs a
    // self-loop" – the loop is found through a second position, which has
    // no self-loop at those bits); the rows are right all the same.
    assert_ne!(found, Outcome::Proved { states: 2 }, "{found:?}");
    let stats = bmc.product_stats().expect("a product was built");
    assert_eq!((stats.edges, stats.nodes, stats.rows), (4, 1, 8));
    assert_eq!(stats.distinct, 2, "the staying and the moving steps' rows");
    assert_eq!(
        stats.leaf_evals, 4,
        "each edge evaluates the action leaf itself"
    );
    assert_eq!(
        stats.walks, 8,
        "two rows × 2 next values × (operand and root)"
    );
}

/// A machine whose initial state enables a strongly fair step that no
/// cycle ever takes: the state is on the prefix only, so the cycle need not
/// avoid it – the prefix may pass through a state the pruning removes from
/// the candidates.  The two-cycle {1, 2} is weakly fair on both its steps;
/// the stuttering loops are unfair under it or under the strong instance.
const PREFIX_ENABLE: &str = r"
----- MODULE PrefixEnable ----
VARIABLE x
Init == x = 0
Once == x = 0 /\ x' = 1
Go == x = 1 /\ x' = 2
Back == x = 2 /\ x' = 1
Next == Once \/ Go \/ Back
Spec == Init /\ [][Next]_x /\ SF_x(Once) /\ WF_x(Go) /\ WF_x(Back)
ReachesTwo == []<>(x = 2)
StuckAtZero == [](x = 0)
====";
/// A fair subcycle inside an unfair maximal component: `Leave` is strongly
/// fair and enabled at 2, and its step leaves for 3, from which there is no
/// way back – so every cycle through 2 is unfair, the component {0, 1, 2}
/// has no fair cycle, and {0, 1} is the fair one.  The stuttering loop at
/// 3, where nothing is enabled, is the other fair cycle; the stuttering
/// loops at 0, 1 and 2 are unfair under the weak instances.
const SUBCYCLE: &str = r"
----- MODULE Subcycle ----
VARIABLE x
Init == x = 0
Go == x = 0 /\ x' = 1
Back == x = 1 /\ x' = 0
Up == x = 1 /\ x' = 2
Down == x = 2 /\ x' = 1
Leave == x = 2 /\ x' = 3
Next == Go \/ Back \/ Up \/ Down \/ Leave
Spec == Init /\ [][Next]_x /\ SF_x(Leave) /\ WF_x(Go) /\ WF_x(Back) /\ WF_x(Up) /\ WF_x(Down)
Zero == []<>(x = 0)
Home == []<>(x = 0 \/ x = 3)
====";

/// Prove `prop` of `src` with the strong-fairness cross-check on: the
/// restriction search runs beside the pruned one, and a disagreement is
/// `Unknown` by name.
fn prove_cross_checked(src: &str, cfg: &str, prop: &str) -> (Outcome, Bmc) {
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
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    bmc.set_fair_cross_check(true);
    let outcome = bmc.prove(10_000, &mut tm).expect("proves");
    (outcome, bmc)
}

/// The pruning (issue #112) decides which temporal assignments the
/// restriction search still enumerates; these are its shapes, each with
/// the restriction search run beside it.
#[test]
fn the_pruned_search_agrees_with_the_restriction_search_on_its_shapes() {
    // The enabling state is on the prefix only: the cycle {1, 2} is fair.
    let (found, bmc) = prove_cross_checked(PREFIX_ENABLE, "SPECIFICATION Spec\n", "ReachesTwo");
    assert_eq!(found, Outcome::Proved { states: 3 }, "{found:?}");
    let s = bmc.search_stats().expect("searched");
    assert!(
        s.vertices_removed >= 1,
        "state 0 left the candidates: {s:?}"
    );
    assert!(s.masks_skipped > 0, "{s:?}");
    // ... and the prefix may pass through it: the lasso for `[](x = 0)`
    // starts at 0, leaves by the strongly fair step and cycles over
    // {1, 2} – the shortest fair cycle, since the one at 1 alone is unfair.
    let (found, bmc) = prove_cross_checked(PREFIX_ENABLE, "SPECIFICATION Spec\n", "StuckAtZero");
    assert_eq!(found, Outcome::Violation { step: 4 }, "{found:?}");
    assert!(bmc.counterexample().is_some());
    // Both fair cycles, {0, 1} and the loop at 3, satisfy `Home`.
    let (found, bmc) = prove_cross_checked(SUBCYCLE, "SPECIFICATION Spec\n", "Home");
    assert_eq!(found, Outcome::Proved { states: 4 }, "{found:?}");
    let removed = bmc.search_stats().map(|s| s.vertices_removed);
    assert!(
        removed.is_some_and(|r| r >= 2),
        "2 leaves the candidates: {removed:?}"
    );
    // `Zero` holds of {0, 1} but not of the loop at 3, which the prefix
    // reaches through 2: the counterexample, found past the pruned state.
    let (found, bmc) = prove_cross_checked(SUBCYCLE, "SPECIFICATION Spec\n", "Zero");
    assert_eq!(found, Outcome::Violation { step: 3 }, "{found:?}");
    assert!(bmc.counterexample().is_some());
}

/// Seventeen strong-fairness instances: more than the restriction search
/// enumerates, which declined by name; the pruning alone answers – a proof
/// on the ring, where every step is witnessed on the only fair cycle, and a
/// counterexample off it.
#[test]
fn seventeen_strong_instances_are_decided_by_the_pruning_alone() {
    let mut src = String::from("----- MODULE Ring18 ----\nVARIABLE x\nInit == x = 0\n");
    let mut steps = Vec::new();
    let mut fairness = Vec::new();
    for i in 0..18 {
        src.push_str(&format!("S{i} == x = {i} /\\ x' = {}\n", (i + 1) % 18));
        steps.push(format!("S{i}"));
        fairness.push(if i < 17 {
            format!("SF_x(S{i})")
        } else {
            format!("WF_x(S{i})")
        });
    }
    src.push_str(&format!("Next == {}\n", steps.join(" \\/ ")));
    src.push_str(&format!(
        "Spec == Init /\\ [][Next]_x /\\ {}\n",
        fairness.join(" /\\ ")
    ));
    src.push_str("Ring == []<>(x = 0)\nElsewhere == []<>(x = 18)\n====\n");
    let (found, bmc) = prove_cross_checked(&src, "SPECIFICATION Spec\n", "Ring");
    assert_eq!(found, Outcome::Proved { states: 18 }, "{found:?}");
    assert_eq!(
        bmc.search_stats().map(|s| s.masks_tried),
        Some(0),
        "no restriction enumerated"
    );
    let (found, bmc) = prove_cross_checked(&src, "SPECIFICATION Spec\n", "Elsewhere");
    assert_eq!(found, Outcome::Violation { step: 35 }, "{found:?}");
    assert!(bmc.counterexample().is_some());
}

/// `P` holds in the first state only; `Q` holds in the second, where `P`
/// no longer does; then the state stays. Under `WF_x(Next)` the first two
/// states move on (the step changes `x` there) and the last may stay, so
/// `[](P => <>Q)` holds: its one `P`-state is followed by a `Q`-state. The product's walk of the root
/// short-circuits `P => <>Q` where `P` is false and never reaches `<>Q`
/// there – whose value must still come from its own recurrence (`Q \/
/// next`), or the `false` it was left at flows back to the first state and
/// the search reports a lasso that does not violate the property.
const HANDOFF: &str = r"
---- MODULE Handoff ----
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 2) \/ (x = 2 /\ x' = 2)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Answered == [](x = 0 => <>(x = 1))
Unanswered == [](x = 1 => <>(x = 0))
====
";

#[test]
fn a_node_the_root_walk_short_circuits_keeps_its_value() {
    let cfg = "SPECIFICATION Spec\n";
    assert_eq!(
        outcome(HANDOFF, cfg, "Answered"),
        Outcome::Proved { states: 3 },
        "a `<>` the walk skipped must not read as false"
    );
    // The control: a response that never comes is never proved. (The
    // solver-read fairness facts of this path offer an unfair candidate
    // here, which the verification refuses – `Unknown`; the explicit-state
    // engine, whose facts are enumerated, reports the fair lasso.)
    let control = outcome(HANDOFF, cfg, "Unanswered");
    assert!(
        !matches!(control, Outcome::Proved { .. }),
        "the violated response is not proved: {control:?}"
    );
}
