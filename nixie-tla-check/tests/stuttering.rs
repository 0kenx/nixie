//! Stuttering in the lasso (issue #51).
//!
//! A TLA+ specification is `Init /\ [][Next]_v`, and `[Next]_v` is
//! `Next \/ UNCHANGED v`: every behaviour may stutter, forever, in any
//! state it reaches. The lasso a temporal property is checked against
//! therefore carries the stuttering step (`Stuttering::Allowed`, the
//! default), and these pin what that changes against the lasso over `Next`
//! alone, which is Apalache's (`--no-stutter`):
//!
//! * a property only stuttering violates is violated – the issue's own
//!   example, `<>(x = 2)` under `x' = x + 1` from `0`, which TLC reports
//!   and Apalache passes;
//! * the oracle's `ManyBoxes` shape, whose "Liveness" passes on the swap
//!   cycle only because a behaviour that stutters in its first state is not
//!   a behaviour of the encoded system;
//! * the stuttering step leaves the **subscript** of `[Next]_v` unchanged
//!   and nothing else, as TLA+ says – under `INIT`/`NEXT` every state
//!   variable, as TLC reads the two-name form;
//! * a fairness assumption rules a stuttering loop out exactly where its
//!   action is enabled, which is `WF`'s ordinary role.

use nixie_core::TermManager;
use nixie_tla::kera::Kera;
use nixie_tla_check::bmc::{Bmc, Outcome, SetupError, SpecRoles};
use nixie_tla_check::temporal::Stuttering;

use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// The issue's example: `x` climbs forever, and no behaviour of `Next`
/// alone ever has `x = 2` false more than twice.
const CLIMB: &str = r"
---- MODULE Climb ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
EventuallyTwo == <>(x = 2)
NeverTwo == [](x # 2)
AlwaysBelowTen == [](x < 10)
====
";

/// Prepare `prop` of `spec` as a lasso check under `INIT`/`NEXT` – every
/// state variable is the subscript – and run it to `depth`.
fn lasso(spec: &str, prop: &str, depth: u32, stuttering: Stuttering) -> Outcome {
    let parsed = nixie_tla_syntax::parse_file(spec).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal(
        &spec,
        module,
        "Init",
        "Next",
        prop,
        &nixie_tla_syntax::TlcConfig::default(),
        stuttering,
        &mut tm,
    )
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    bmc.check(depth, &mut tm).expect("checks")
}

/// Prepare `prop` of `src` under the `SPECIFICATION` its `.cfg` names, the
/// subscript read off the formula's `[Next]_v`; the verdict and the checker.
fn spec_lasso(
    src: &str,
    cfg: &str,
    prop: &str,
    depth: u32,
    stuttering: Stuttering,
) -> Result<(Outcome, Bmc), SetupError> {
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
        stuttering,
        &mut tm,
    )?;
    bmc.set_check_deadlocks(false);
    bmc.set_conflict_limit(20_000);
    let outcome = bmc.check(depth, &mut tm).expect("checks");
    Ok((outcome, bmc))
}

/// `<>(x = 2)` under `x' = x + 1` from `0`: the behaviour that stutters in
/// its first state never reaches 2, and is a behaviour of the
/// specification. TLC reports it; a lasso over `Next` alone cannot, and
/// answers "no violating lasso" at every length.
#[test]
fn a_property_only_stuttering_violates_is_violated() {
    for depth in 1..=5 {
        assert_eq!(
            lasso(CLIMB, "EventuallyTwo", depth, Stuttering::Allowed),
            Outcome::Violation { step: 1 },
            "depth {depth}"
        );
        assert_eq!(
            lasso(CLIMB, "EventuallyTwo", depth, Stuttering::Excluded),
            Outcome::NoViolationWithin(depth),
            "depth {depth}, without the stuttering step"
        );
    }
}

/// A loop that stutters is identified as such on the counterexample: one
/// step of its loop leaves the state unchanged, the closing step.
#[test]
fn a_stuttering_loop_is_recognised() {
    let parsed = nixie_tla_syntax::parse_file(CLIMB).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal(
        &spec,
        module,
        "Init",
        "Next",
        "EventuallyTwo",
        &nixie_tla_syntax::TlcConfig::default(),
        Stuttering::Allowed,
        &mut tm,
    )
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    assert_eq!(
        bmc.check(3, &mut tm).expect("checks"),
        Outcome::Violation { step: 1 }
    );
    assert_eq!(bmc.stuttering(), Stuttering::Allowed);
    assert_eq!(bmc.loop_start(), Some(1));
    assert_eq!(bmc.loop_stutters(), Some(1));
    // The trace is two states and one value: the first state, then the
    // loop's, which is the first state again.
    let trace = bmc.counterexample().expect("a trace");
    assert_eq!(trace.states.len(), 2);
    let itf = bmc.counterexample_itf("Climb").expect("ITF");
    assert_eq!(itf["loop"], serde_json::json!(1), "{itf}");
}

/// A `[]` the stuttering behaviour satisfies is not refuted by it: the
/// climb that stutters stays below ten, and so does the one that does not.
#[test]
fn a_box_the_stuttering_behaviour_satisfies_is_not_refuted() {
    assert_eq!(
        lasso(CLIMB, "AlwaysBelowTen", 8, Stuttering::Allowed),
        Outcome::NoViolationWithin(8)
    );
}

/// A diamond the moving behaviour satisfies is refuted by the stuttering
/// one: `<>(x = 1)` holds of every behaviour of `Next` alone, and not of
/// the one that stutters in the first state.
///
/// (A loop that mixes stuttering and moving steps is never the *shortest*
/// violation of a property over state predicates: deleting a stuttering
/// step from a closed walk leaves a closed walk of the same states, and a
/// property built from `[]`/`<>` over state predicates cannot tell the two
/// apart. What the stuttering step adds is the loop that stutters
/// **entirely** – the behaviour that stays in one state forever.)
#[test]
fn a_diamond_the_moving_behaviour_satisfies_is_refuted_by_the_stuttering_one() {
    let src = CLIMB.replace(
        "NeverTwo == [](x # 2)",
        "NeverTwo == [](x # 2)\nReachesOne == <>(x = 1)",
    );
    assert_eq!(
        lasso(&src, "ReachesOne", 3, Stuttering::Allowed),
        Outcome::Violation { step: 1 }
    );
    assert_eq!(
        lasso(&src, "ReachesOne", 3, Stuttering::Excluded),
        Outcome::NoViolationWithin(3)
    );
}

/// Apalache's `ManyBoxes`: the swap cycle `(0,1) ↔ (1,0)` has `x = 1`
/// every other state, so `[]<>(x = 1)` holds of it – and of no behaviour
/// that stutters in its first state, which `Init /\ [][Next]_vars` has. The
/// oracle's "Liveness" cell passes on the cycle alone; TLC finds the
/// stuttering counterexample.
const MANY_BOXES: &str = r"
---- MODULE ManyBoxes ----
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Int;
    y
Init == /\ x = 0
       /\ y = 1
Next == /\ x' = y
       /\ y' = x
vars == <<x, y>>
Spec == Init /\ [][Next]_vars
FairSpec == Init /\ [][Next]_vars /\ WF_vars(Next)
Liveness == []<>(x = 1)
FalseLiveness == []<>(x = 2)
====
";

#[test]
fn the_oracles_many_boxes_liveness_is_violated_by_stuttering() {
    for depth in 1..=4 {
        assert_eq!(
            spec_lasso(
                MANY_BOXES,
                "SPECIFICATION Spec\n",
                "Liveness",
                depth,
                Stuttering::Excluded
            )
            .expect("prepares")
            .0,
            Outcome::NoViolationWithin(depth),
            "the oracle, depth {depth}"
        );
    }
    let (found, bmc) = spec_lasso(
        MANY_BOXES,
        "SPECIFICATION Spec\n",
        "Liveness",
        4,
        Stuttering::Allowed,
    )
    .expect("prepares");
    assert_eq!(found, Outcome::Violation { step: 1 });
    assert_eq!(bmc.loop_stutters(), Some(1));
    assert_eq!(
        bmc.verification(),
        Some(&nixie_tla_check::bmc::Verification::Replayed)
    );
    // With `WF_vars(Next)` the stuttering loop is unfair – `⟨Next⟩_vars`
    // is enabled in both states – and the swap cycle, which takes it, is
    // fair and satisfies the property.
    for depth in 1..=4 {
        assert_eq!(
            spec_lasso(
                MANY_BOXES,
                "SPECIFICATION FairSpec\n",
                "Liveness",
                depth,
                Stuttering::Allowed
            )
            .expect("prepares")
            .0,
            Outcome::NoViolationWithin(depth),
            "under WF, depth {depth}"
        );
    }
    // `FalseLiveness` is violated either way, and under fairness too: no
    // behaviour has `x = 2`. The stuttering loop that breaks it at one step
    // is unfair, so the fair one found is the swap cycle's, two steps in.
    let (found, bmc) = spec_lasso(
        MANY_BOXES,
        "SPECIFICATION FairSpec\n",
        "FalseLiveness",
        4,
        Stuttering::Allowed,
    )
    .expect("prepares");
    assert_eq!(found, Outcome::Violation { step: 2 });
    assert_eq!(bmc.loop_stutters(), Some(0));
}

/// A fairness assumption rules a stuttering loop out exactly where its
/// action is enabled. `Step` is enabled at `x = 0` only: stuttering there is
/// unfair under `WF_x(Step)`, and the behaviour that climbs to 1 and then
/// stutters forever is fair – `Step` is not enabled at `x = 1` – and
/// satisfies `<>(x = 1)`. Without the assumption the stuttering loop at `0`
/// is a counterexample.
const ENABLED_ONCE: &str = r"
---- MODULE EnabledOnce ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Step == x < 1 /\ x' = x + 1
Next == Step \/ (x = 1 /\ x' = x)
Spec == Init /\ [][Next]_x
FairSpec == Init /\ [][Next]_x /\ WF_x(Step)
EventuallyOne == <>(x = 1)
====
";

#[test]
fn fairness_rules_a_stuttering_loop_out_where_its_action_is_enabled() {
    assert_eq!(
        spec_lasso(
            ENABLED_ONCE,
            "SPECIFICATION Spec\n",
            "EventuallyOne",
            3,
            Stuttering::Allowed
        )
        .expect("prepares")
        .0,
        Outcome::Violation { step: 1 }
    );
    for depth in 1..=4 {
        assert_eq!(
            spec_lasso(
                ENABLED_ONCE,
                "SPECIFICATION FairSpec\n",
                "EventuallyOne",
                depth,
                Stuttering::Allowed
            )
            .expect("prepares")
            .0,
            Outcome::NoViolationWithin(depth),
            "depth {depth}"
        );
    }
}

/// The stuttering step leaves the **subscript** unchanged and nothing
/// else. With `[Next]_x`, a step that keeps `x` and moves `y` is a step of
/// the specification however `Next` constrains `y`; `[](y = 0)` is violated
/// by it, and is not by a stuttering step that kept `y` too. Under
/// `INIT`/`NEXT` every variable is the subscript – TLC's reading – and the
/// same property holds within the bound.
const SUBSCRIPT: &str = r"
---- MODULE Subscript ----
EXTENDS Integers
VARIABLES x, y
Init == /\ x = 0
       /\ y = 0
Next == /\ x' = x + 1
       /\ y' = y
Spec == Init /\ [][Next]_x
YStaysZero == [](y = 0)
====
";

#[test]
fn the_stuttering_step_leaves_the_subscript_unchanged_and_nothing_else() {
    // Two steps: the step that moves `y` is the one that enters the loop's
    // state, and a lasso closes on its **whole** state – so the loop is
    // `(0, 1)` repeated, entered by the `[Next]_x`-stuttering step that left
    // `y` free.
    let (found, bmc) = spec_lasso(
        SUBSCRIPT,
        "SPECIFICATION Spec\n",
        "YStaysZero",
        3,
        Stuttering::Allowed,
    )
    .expect("prepares");
    assert_eq!(found, Outcome::Violation { step: 2 });
    // The violating step moves `y` and keeps `x`: not a stuttering step of
    // the whole state, and the loop is made of such steps or of the
    // stuttering kind – either way the replay confirms it.
    assert_eq!(
        bmc.verification(),
        Some(&nixie_tla_check::bmc::Verification::Replayed)
    );
    let trace = bmc.counterexample().expect("a trace");
    assert_eq!(trace.states.len(), 3);
    // `y` left 0 on the step the solver chose to enter the loop's state
    // (or on the one before it): wherever the loop starts, its states all
    // have `y # 0`, and none of its steps moves.
    let l = bmc.loop_start().expect("a loop");
    assert!(l >= 1);
    for st in &trace.states[l..] {
        assert_ne!(
            st.get(&nixie_tla::Name::from("y")),
            Some(&nixie_tla::Value::Int(0)),
            "the loop's state has `y # 0`: {st:?}"
        );
    }
    assert_ne!(
        trace.states[1].get(&nixie_tla::Name::from("y")),
        Some(&nixie_tla::Value::Int(0)),
        "a `[Next]_x`-stuttering step leaves `y` free: {:?}",
        trace.states[1]
    );
    assert!(bmc.loop_stutters().is_some_and(|n| n > 0));
    // Under `INIT`/`NEXT` every variable is the subscript: no step keeps
    // `x` and moves `y`.
    assert_eq!(
        lasso(SUBSCRIPT, "YStaysZero", 3, Stuttering::Allowed),
        Outcome::NoViolationWithin(3)
    );
}

/// A primed subscript is not a TLA+ subscript: `[Next]_x'` is declined
/// where the formula is read (`safety_form`, as any conjunct it cannot
/// preserve), and a caller handing the checker one directly – a
/// `SpecRoles` built by hand – is declined by level rather than given a
/// lasso over a specification nobody wrote. Under `--no-stutter` the
/// subscript is not read at all.
#[test]
fn a_primed_subscript_is_declined() {
    let src = r"
---- MODULE PrimedSub ----
VARIABLE x
Init == x = 0
Next == x' = x
Bad == Init /\ [][Next]_x'
P == [](x = 0)
====
";
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let form =
        nixie_tla_syntax::safety_form(&spec, module, &nixie_tla_syntax::check_spec(&spec), "Bad");
    assert!(
        matches!(
            form,
            Err(nixie_tla_syntax::BehaviorFormError::Unsupported(
                nixie_tla_syntax::UnsupportedClause::Other { ref rendered, .. }
            )) if rendered == "[][Next]_x'"
        ),
        "{form:?}"
    );

    // Handed to the checker directly.
    let prime = nixie_tla_syntax::parse_expr_str("x'").expect("parses");
    let roles = SpecRoles {
        init: vec![nixie_tla_syntax::RoleSource::Name {
            name: "Init".to_string(),
            home: module,
            through: Vec::new(),
        }],
        next: nixie_tla_syntax::RoleSource::Name {
            name: "Next".to_string(),
            home: module,
            through: Vec::new(),
        },
        inv: &["P"],
        constraints: &[],
        subscript: Some(nixie_tla_syntax::RoleSource::Expr {
            expr: &prime,
            home: module,
            through: Vec::new(),
        }),
    };
    let mut tm = TermManager::new();
    let err = Bmc::prepare_temporal_spec(
        &spec,
        module,
        roles.clone(),
        "P",
        &[],
        &nixie_tla_syntax::TlcConfig::default(),
        Stuttering::Allowed,
        &mut tm,
    )
    .err()
    .expect("a primed subscript is not a subscript");
    assert!(
        matches!(err, SetupError::Level { role, .. } if role == "the subscript of `[][Next]_v`"),
        "{err:?}"
    );
    // Not read at all under `--no-stutter`: the lasso is over `Next` alone.
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal_spec(
        &spec,
        module,
        roles,
        "P",
        &[],
        &nixie_tla_syntax::TlcConfig::default(),
        Stuttering::Excluded,
        &mut tm,
    )
    .expect("prepares");
    bmc.set_check_deadlocks(false);
    assert_eq!(
        bmc.check(2, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(2)
    );
}

/// The kernel shape: the rewritten `Next` is `Next \/ UNCHANGED v` for the
/// subscript as written, and `Next` alone without the stuttering step.
#[test]
fn the_rewritten_next_carries_the_stuttering_disjunct() {
    let name = |n: &str| Kera::Var(nixie_tla::kera::Name::from(n)).rc();
    let vars = vec!["x".to_string(), "y".to_string()];
    let init = Kera::Bool(true).rc();
    let next = name("Next");
    let prop = nixie_tla::kera::Temporal::Node(Kera::Bool(true).rc());
    let unchanged = Kera::Eq(name("x"), Kera::Prime(name("x")).rc()).rc();
    let with = nixie_tla_check::temporal::encode(
        init.clone(),
        next.clone(),
        &prop,
        &vars,
        &[],
        Some(unchanged.clone()),
    );
    let without = nixie_tla_check::temporal::encode(init, next, &prop, &vars, &[], None);
    // The transition relation is the first conjunct of each rewritten `Next`.
    let conjuncts = |t: &nixie_tla::kera::KeraRef| -> Vec<nixie_tla::kera::KeraRef> {
        match t.as_ref() {
            Kera::And(xs) => xs.clone(),
            _ => vec![t.clone()],
        }
    };
    assert_eq!(
        conjuncts(&with.next)[0],
        Kera::Or(vec![name("Next"), unchanged]).rc()
    );
    assert_eq!(conjuncts(&without.next)[0], name("Next"));
}
