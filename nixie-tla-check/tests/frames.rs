//! Frame analysis: candidate universes for set-valued state variables
//! (issue #20).
//!
//! The tests here are the analysis in isolation – the shape of the universe
//! a transition relation implies – plus the integration behaviours the issue
//! names as soundness hazards, through [`crate::bmc::Bmc`].

use nixie_core::TermManager;
use nixie_tla::Lowerer;
use nixie_tla_check::bmc::{Bmc, Outcome};
use nixie_tla_check::frames::{self, Input};

fn lower(src: &str, name: &str) -> nixie_tla::KeraRef {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    low.lower_named(&module, name).expect("lowers")
}

fn module(body: &str) -> String {
    format!("---- MODULE M ----\nEXTENDS Naturals\nVARIABLE s, t\n{body}\n====\n")
}

/// The universe of `s` under a removal-only transition: exactly `Init`'s
/// elements – removal cannot introduce what was never there.
#[test]
fn removal_only_keeps_the_initial_universe() {
    let src = module(
        "Init == s = {\"a\", \"b\"}\n         Next == \\/ \\E x \\in s : s' = s \\ {x}\n               \\/ s' = s",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    assert_eq!(u.len(), 2, "the two initial elements: {u:?}");
}

/// `v' = v \cup {..}` under an existential over `v` itself: the universe is
/// the fixpoint of inheritance plus the added elements, which here stay
/// within the initial members plus the added literals.
#[test]
fn extension_under_self_binder_reaches_a_fixpoint() {
    let src = module(
        "Init == s = {1, 2}\n         Next == \\/ \\E x \\in s : s' = s \\cup {x}\n               \\/ s' = s",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    assert_eq!(u.len(), 2, "adding an existing member grows nothing: {u:?}");
}

/// Arithmetic-generated elements are ground-evaluated and deduplicated by
/// value: `x + 1` added to `s` over a binder whose domain is `1`, twice
/// spelled, gives the *values* `1` and `2`, not a growing family of
/// distinct spellings of them. Over the variable itself (`\E x \in s`)
/// the same addition grows by one a round for as long as the budget allows
/// and is no fixpoint at any round cap: it frames nothing
/// (`a_universe_still_growing_at_the_round_cap_is_not_a_frame`).
#[test]
fn arithmetic_elements_collapse_to_values() {
    let src = module(
        "Init == s = {1}\n         Next == \\/ \\E x \\in {1, 1 + 0} : s' = s \\cup {x + 1}\n               \\/ s' = s",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    assert_eq!(u.len(), 2, "the values 1 and 2, once each: {u:?}");
}
/// An assignment the walk cannot read – here a set rebuilt from a function
/// constructor, read as a set – leaves the variable **unframed**, even
/// though `Init` gave it an element. The first version of this test pinned
/// the opposite ("`Init`'s own elements are all the universe ever claims"),
/// which is exactly the frame `--paranoid` falsified on `Rand.tla`: the
/// members the unreadable site adds are unknown, so no smaller universe is
/// a superset of them.
#[test]
fn an_unreadable_assignment_leaves_the_variable_unframed() {
    let src = module("Init == s = {1}\n         Next == s' = [x \\in 1..3 |-> x]");
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    assert!(
        !frames.universe.contains_key("s"),
        "unframed: {:?}",
        frames.universe
    );
}

/// A set-valued conditional is read as both of its branches: an
/// over-approximation in the sound direction, not a refusal.
#[test]
fn a_conditional_assignment_reads_both_branches() {
    let src =
        module("Init == s = {1}\n         Next == s' = IF x \\in s THEN s \\cup {2} ELSE {3}");
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    assert_eq!(u.len(), 3, "{{1, 2, 3}}: {u:?}");
}

// ======== the integration behaviours, through the checker ========

fn claim(spec: &str, inv: &str) -> Outcome {
    let parsed = nixie_tla_syntax::parse_file(spec).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare(&spec, module, "Init", "Next", inv, &[], &mut tm).expect("prepares");
    bmc.check(2, &mut tm).expect("checks")
}

/// The Channel shape – the corpus's headline blocker: a quantifier over a
/// set-valued variable whose transition removes a member under a binder over
/// the same set. With frames it checks, and the honest answer is no
/// violation within the bound.
#[test]
fn the_channel_shape_checks_to_a_verdict() {
    let src = r#"
---- MODULE Ch ----
EXTENDS Naturals
VARIABLE waitC
Init == waitC = {"c1", "c2"}
Next == \/ \E t \in waitC : waitC' = waitC \ {t}
        \/ waitC' = waitC
Inv == \A x \in waitC : x # "zz"
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::NoViolationWithin(2));
}

/// The issue's own regression: an invariant `\A x \in s : x > 0` with
/// `s' = s \cup {-1}` reachable **must** report the violation – a frame that
/// hid the added member would be the unsound direction.
#[test]
fn an_added_violating_member_is_still_found() {
    let src = r#"
---- MODULE Add ----
EXTENDS Naturals
VARIABLE s
Init == s = {1, 2}
Next == \/ s' = s \cup {-1}
        \/ s' = s
Inv == \A x \in s : x > 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 1 });
}

/// A violation reachable only through *two* framed steps – remove a good
/// element, then read the invariant – still reports.
#[test]
fn a_violation_through_two_framed_steps_is_found() {
    let src = r#"
---- MODULE RM ----
EXTENDS Naturals
VARIABLE s
Init == s = {5, 7}
Next == \E x \in s : s' = s \ {x}
Inv == 5 \in s \/ 7 \in s
====
"#;
    // Removing both members takes two steps; the invariant breaks at step 2.
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 2 });
}

/// `~\E x \in s : P` under frames is a universal claim over the universe –
/// not skolemized, and not silently satisfied.
#[test]
fn a_negated_existential_over_a_framed_set_is_checked() {
    // The existential is satisfiable (2 \in s), so its negation fails the
    // invariant at step 0.
    let src = r#"
---- MODULE NE ----
EXTENDS Naturals
VARIABLE s
Init == s = {2}
Next == s' = s
Inv == ~\E x \in s : x = 2
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 0 });
}

/// Issue #20 step 4: a positive existential over an **unconstrained
/// `CONSTANT`** – no frame, no arena – skolemizes instead of declining:
/// `\E d \in Data : Send(d)` becomes `c \in Data /\ Send(c)`, the
/// membership kept as a set-theory constraint. `Channel.tla` is the corpus
/// cell this shape comes from.
#[test]
fn existential_over_symbolic_constant_encodes() {
    let src = r#"
---- MODULE Sk ----
CONSTANT Data
VARIABLE x
Init == x = "e0"
Send(d) == x' = d
Next == (\E d \in Data : Send(d)) \/ (x' = x)
Inv == x # "bad"
====
"#;
    // `Data` is unpinned, and a `CONSTANT` is universally quantified: the
    // instance `Data = {"bad"}` is legal, `\E d \in Data` may pick "bad",
    // and the invariant genuinely breaks. The negated invariant forces
    // `x' = "bad"`, so the witness reads back and the violation is reported.
    // Before the skolemization this was a decline: "a set-valued term with
    // no candidate list".
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 1 });
}

/// The skolem's membership constraint is not decoration: `c \in Data`
/// participates, so an invariant contradicting membership *fails* through
/// the witness – the rewrite is satisfiability-exact, not a free choice.
#[test]
fn skolem_membership_constrains_the_witness() {
    let src = r#"
---- MODULE Sk2 ----
CONSTANT Data
ASSUME Data = {"e1", "e2"}
VARIABLE x
Init == x = "e0"
Next == \E d \in Data : x' = d
Inv == x \notin Data
====
"#;
    // Step 0 has x = "e0" and Inv says x \notin Data – fine (e0 is not
    // asserted to be in Data... and also not asserted out). Step 1 takes
    // the witness c with c \in Data and x' = c – the `ASSUME` pins Data to
    // two strings, so c reads back – and x' \in Data breaks the invariant.
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 1 });
}

/// With `Data` **completely** unconstrained, a `CONSTANT` is universally
/// quantified: the instance `Data = {"e0"}` is legal and `x \notin Data`
/// fails in the initial state. That step-0 violation needs no witness, and
/// it is reported and replayed.
///
/// This test used to expect `Unknown` here – "the solver leaves the witness
/// string undecided" – and it was passing for the wrong reason: the witness
/// was **one rigid constant** for the whole unrolling, so the readback of
/// state 0 asked for a variable the depth-0 query had never constrained
/// (it belongs to `Next@0`). With one witness per step, state 0 of a step-0
/// counterexample has none to read, and the real violation comes through.
#[test]
fn an_unpinned_constant_makes_the_step_zero_violation() {
    let src = r#"
---- MODULE Sk3 ----
CONSTANT Data
VARIABLE x
Init == x = "e0"
Next == \E d \in Data : x' = d
Inv == x \notin Data
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 0 });
}

/// The same with the initial state safe: the step-1 violation goes through
/// the witness, which the query constrains (`d \in Data /\ x' = d`) and
/// the readback decides – once per step, from the state the quantifier is
/// evaluated in.
#[test]
fn a_witness_the_query_constrains_reads_back() {
    let src = r#"
---- MODULE Sk4 ----
CONSTANT Data
VARIABLE x
Init == x = "e0"
Next == \E d \in Data : x' = d
Inv == x = "e0" \/ x \notin Data
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    assert_eq!(
        bmc.check(2, &mut tm).expect("checks"),
        Outcome::Violation { step: 1 }
    );
    assert_eq!(
        bmc.verification(),
        Some(&nixie_tla_check::bmc::Verification::Replayed)
    );
}

/// The other side of that coin: the witness of an existential over an
/// **unframed** set is a concrete (symbolic) member where another variable
/// receives it. `Init == sent = {}` is readable, `sent' = sent \cup {c}`
/// under `\E d \in Data : Send(d)` grows `sent` by exactly the witness,
/// and `sent` is framed with it – the Channel shape, which must keep
/// checking: without the witness among the candidates, `\A m \in sent : …`
/// would skip the message just added.
#[test]
fn a_witness_received_by_a_framed_variable_is_its_candidate() {
    let src = r#"
---- MODULE Chan ----
CONSTANT Data
VARIABLE sent
Init == sent = {}
Send(d) == sent' = sent \cup {d}
Next == \E d \in Data : Send(d)
====
"#;
    let init = lower(src, "Init");
    let next = lower(src, "Next");
    let syms = nixie_tla::lower::Syms::from_names(["Data".to_string()]);
    let next = nixie_tla::lower::skolemize_with_syms_at(&next, true, &syms);
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["sent".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("sent").expect("`sent` is framed");
    assert_eq!(u.len(), 1, "the witness: {u:?}");
    assert!(
        u.iter().any(|e| {
            let text = format!("{e:?}");
            text.contains(nixie_tla::lower::SKOLEM_MARK)
        }),
        "{u:?}"
    );
}

/// Issue #20 step 5: a function constructor over `DOMAIN` of a state
/// function – the bag-update shape – instantiates over the domain's key
/// universe instead of declining. `token' = [n \in DOMAIN token |-> …]` was
/// "a set-valued term with no candidate list".
#[test]
fn fundef_over_domain_of_a_state_function_checks() {
    let src = r#"
---- MODULE BagUpd ----
EXTENDS Naturals
VARIABLE token
Init == token = [n \in {"e1", "e2"} |-> 2]
Next == token' = [n \in DOMAIN token |-> IF n = "e1" THEN 0 ELSE token[n]]
Inv == token["e1"] >= 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::NoViolationWithin(2));
}

/// The update must be *able* to break the invariant – the key universe may
/// over-approximate presence (solver-mediated) but never over-constrain the
/// transition: `token["e1"]` must reach 0.
#[test]
fn bag_update_reaches_its_violation() {
    let src = r#"
---- MODULE BagUpd2 ----
EXTENDS Naturals
VARIABLE token
Init == token = [n \in {"e1", "e2"} |-> 2]
Next == token' = [n \in DOMAIN token |-> IF n = "e1" THEN 0 ELSE token[n]]
Inv == token["e1"] > 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 1 });
}

/// An `EXCEPT` at an **in-domain** key: the value the update writes is
/// visible to a quantifier over `DOMAIN` (instantiated over the key
/// universe), so the violation is found and replays.
#[test]
fn except_update_is_visible_to_domain_quantifiers() {
    let src = r#"
---- MODULE BagUpd3 ----
EXTENDS Naturals
VARIABLE token
Init == token = [n \in {"e1"} |-> 2]
Next == token' = [token EXCEPT !["e1"] = 0]
Inv == \A n \in DOMAIN token : token[n] > 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 1 });
}

/// An `EXCEPT` at a **fresh** key keeps the domain – Apalache's both
/// `FunExcept` rules copy `dom(f)` unchanged and TLC errors on the shape,
/// so no checkable specification relies on the result. The invisible write
/// must not invent a domain member (which would be a spurious violation).
#[test]
fn except_at_a_fresh_key_keeps_the_domain() {
    let src = r#"
---- MODULE BagUpd4 ----
EXTENDS Naturals
VARIABLE token
Init == token = [n \in {"e1"} |-> 2]
Next == token' = [token EXCEPT !["e9"] = 0]
Inv == \A n \in DOMAIN token : token[n] > 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::NoViolationWithin(2));
}

// ======== issue #29: temporal properties as lassoes ========

/// Lasso checks go through the same `claim`-shaped helper, but with the
/// temporal entry point; the outcome is the ordinary one – a violating
/// lasso is a `Violation`, a bound with none is `NoViolationWithin`.
///
/// Without the stuttering step (issue #51): the lengths pinned below are
/// those of a lasso over `Next` alone, which is Apalache's and what the
/// tableau's own mechanics are about. With it, a loop may stutter in any
/// state, and a property an `<>` leads is refuted one step into the first
/// state that falsifies its operand – `tests/stuttering.rs`.
fn lasso(spec: &str, prop: &str, depth: u32) -> Outcome {
    let parsed = nixie_tla_syntax::parse_file(spec).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal(
        &spec,
        module,
        "Init",
        "Next",
        prop,
        &nixie_tla_syntax::TlcConfig::default(),
        nixie_tla_check::temporal::Stuttering::Excluded,
        &mut tm,
    )
    .expect("prepares");
    bmc.check(depth, &mut tm).expect("checks")
}

/// A two-state cycle: `[](x = 1)` is false on it (x is 0 every other
/// state), `[](x < 2)` is true, `<>(x = 5)` is false, `<>(x = 1)` is true.
/// The lasso closes on the cycle; the verdicts are the textbook ones.
#[test]
fn a_box_and_a_diamond_on_a_two_cycle() {
    let src = r#"
---- MODULE Cyc ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 0
====
"#;
    for (prop, want) in [
        // A two-state cycle's shortest lasso is **two** steps, `s0 → s1 →
        // s0`, the loop starting in the first state (`__InLoop` turns true
        // on the step into it). It was found at three, rotated to start in
        // `s1`, while the tableau also fixed `unroll` at `Init`: for a loop
        // starting in the first state that contradicts the step-0 equation
        // whenever a `[]` argument is false there (see `temporal.rs`).
        ("BoxFalse == [](x = 1)", Outcome::Violation { step: 2 }),
        ("BoxTrue == [](x < 2)", Outcome::NoViolationWithin(4)),
        // A diamond is refuted as soon as the loop is shown to never hit
        // its operand – at the close s2 = s1, one state before a box needs.
        ("DiaFalse == <>(x = 5)", Outcome::Violation { step: 2 }),
        ("DiaTrue == <>(x = 1)", Outcome::NoViolationWithin(4)),
    ] {
        let _ = src;
        let with_prop = format!(
            "---- MODULE Cyc ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE 0\n{prop}\n====\n"
        );
        let name = prop.split(" ==").next().unwrap_or("");
        assert_eq!(lasso(&with_prop, name, 4), want, "{name}");
    }
}

/// The bound is honest: on a counter that reaches 3 at step 3 and stays,
/// the lasso closes at s4 = s3, so `<>(x = 5)` – never true – is refuted at
/// depth 4 and **not at depth 3** (no lasso of 3 steps or fewer exists:
/// s0..s3 are all distinct). "Nothing within k" is a bound, never a proof.
/// And `<>(x = 3)` *holds* on that lasso – the lasso is a real behaviour.
#[test]
fn the_bound_is_where_the_lasso_closes() {
    let src = r#"
---- MODULE Cnt ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x >= 3 THEN x ELSE x + 1
Never == <>(x = 5)
Holds == <>(x = 3)
====
"#;
    assert_eq!(lasso(src, "Never", 3), Outcome::NoViolationWithin(3));
    assert_eq!(lasso(src, "Never", 4), Outcome::Violation { step: 4 });
    assert_eq!(lasso(src, "Holds", 6), Outcome::NoViolationWithin(6));
}

/// Apalache's `ManyBoxes`/`ManyDiamonds` shapes: redundant `[]`/`<>`
/// nestings over a two-cycle. `[][][][]<>(x = 1)` holds (x is 1 every
/// other state); `<><><><>(x = 2)` does not.
#[test]
fn nested_boxes_and_diamonds() {
    let src = r#"
---- MODULE Nest ----
EXTENDS Naturals
VARIABLES x, y
Init == /\ x = 0 /\ y = 1
Next == /\ x' = y /\ y' = x
Boxes == [][][][][]<>(x = 1)
BoxesBad == [][][][][][](x = 1)
DiamondsBad == <><><><><>(x = 2)
====
"#;
    assert_eq!(lasso(src, "Boxes", 6), Outcome::NoViolationWithin(6));
    // The cycle `(0,1) → (1,0) → (0,1)`, two steps, the loop starting in
    // the first state – where `x = 1` is false.
    assert_eq!(lasso(src, "BoxesBad", 6), Outcome::Violation { step: 2 });
    assert_eq!(lasso(src, "DiamondsBad", 6), Outcome::Violation { step: 2 });
}

/// `<>[]P` and `[]<>P` over a counter that settles: `<>[](x = 3)` holds
/// (it settles at 3), `<>[](x < 3)` does not, `[]<>(x = 0)` does not.
#[test]
fn diamond_box_and_box_diamond() {
    let src = r#"
---- MODULE Settle ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x >= 3 THEN x ELSE x + 1
Good == <>[](x = 3)
Bad == <>[](x < 3)
Bad2 == []<>(x = 0)
====
"#;
    assert_eq!(lasso(src, "Good", 6), Outcome::NoViolationWithin(6));
    // Both are refuted at the first close s4 = s3 (a diamond is refuted as
    // soon as the loop is shown never to satisfy its operand).
    assert_eq!(lasso(src, "Bad", 6), Outcome::Violation { step: 4 });
    assert_eq!(lasso(src, "Bad2", 6), Outcome::Violation { step: 4 });
}

/// A construct the tableau has no rule for is **declined by name**, never
/// dropped: fairness, temporal quantifiers, a primed leaf, `-+->`.
#[test]
fn unsupported_temporal_constructs_decline_by_name() {
    let base = r#"
---- MODULE Dec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
{prop}
====
"#;
    // An action as the operand of a temporal operator is a leaf the tableau
    // reads on each step (`[]<>(x' # x)` below, `TemporalPropsOverActions`);
    // one *beside* a temporal operator under a propositional node would
    // reach an `Init` equation, where a prime means nothing – declined.
    for (prop, needle) in [
        ("P == [](<>(x = 1) \\/ (x' # x))", "action-level"),
        ("P == WF_x(x' # x)", "fairness"),
        ("P == \\EE y : [](x = y)", "temporal quantifier"),
    ] {
        let src = base.replace("{prop}", prop);
        let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
        let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
        let module = spec.root_module().expect("root");
        let mut tm = TermManager::new();
        let err = Bmc::prepare_temporal(
            &spec,
            module,
            "Init",
            "Next",
            "P",
            &nixie_tla_syntax::TlcConfig::default(),
            nixie_tla_check::temporal::Stuttering::Excluded,
            &mut tm,
        )
        .err()
        .unwrap_or_else(|| panic!("`{prop}` must be declined"));
        let msg = err.to_string();
        assert!(msg.contains(needle), "`{prop}` names `{needle}`: {msg}");
    }
    // The action operand itself is read, and on `Next == x' = x` it is never
    // taken: `x' # x` fails on every step, so `[]<>(x' # x)` has no lasso.
    let src = base.replace("{prop}", "P == []<>(x' # x)");
    assert_eq!(lasso(&src, "P", 3), Outcome::Violation { step: 1 });
}

/// Issue #44, end to end: the lasso encoding's depth-8 query on a bounded
/// counter was answered a wrong `unsat` by the in-process solver – an
/// inprocessing round ran inside the `push` scope and its retirements
/// rested on scope-owned clauses. With the round confined to the base
/// scope (and inprocessing **on**, the shipped default), the lasso is
/// found at depth 8 and replayed.
#[test]
fn a_lasso_is_found_with_inprocessing_on() {
    let src = r#"
---- MODULE MBC ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = IF x >= 7 THEN x ELSE x + 1
W == <>(x = 999)
====
"#;
    assert_eq!(lasso(src, "W", 8), Outcome::Violation { step: 8 });
    // And nothing within 7: s0..s7 are distinct, so no shorter lasso exists.
    assert_eq!(lasso(src, "W", 7), Outcome::NoViolationWithin(7));
}

/// `s \in SUBSET (1..3)` is readable – `s`'s members are among `1..3` – and
/// the skolemized `Next`, `s' = (s \ {c}) \cup {c + c}`, grows that
/// universe by the witness's sum: a term over the per-step witness `c` that
/// denotes exactly the member the step adds. Read as "unreadable" this
/// assignment poisoned `s` (and took a `MCConsensus.tla` deadlock verdict
/// with it); read as *nothing*, it left `s` at the empty universe, which
/// the witness then grew to one term – the frame `--paranoid` falsified on
/// `Rand.tla`. Both universes were wrong.
#[test]
fn a_subset_membership_is_read_as_its_base_and_the_witness_is_a_candidate() {
    let src = module(
        "Init == s \\in SUBSET (1..3)\n         Next == \\E x \\in s : s' = (s \\ {x}) \\cup {x + x}",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let next = nixie_tla::lower::skolemize_infinite_existentials_at(&next, true);
    let next = nixie_tla::lower::skolemize_with_syms_at(
        &next,
        true,
        &nixie_tla::lower::Syms::from_names(["s".to_string()]),
    );
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("`s` is framed");
    let ints: Vec<&str> = u
        .iter()
        .filter_map(|e| match e.as_ref() {
            nixie_tla::Kera::Int(i) => Some(i.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(ints, ["1", "2", "3"], "{u:?}");
    assert!(
        u.iter()
            .any(|e| { format!("{e:?}").contains(nixie_tla::lower::SKOLEM_MARK) }),
        "the witness's sum: {u:?}"
    );
    assert_eq!(u.len(), 4, "{u:?}");
}

/// An assignment with no certain-superset reading – `s \in P` for an
/// unpinned `CONSTANT` set – poisons the variable: nothing the transitions
/// grow can be a superset of members nobody can name, and `s` stays
/// unframed whatever the skolemized `Next` adds to it.
#[test]
fn an_unreadable_membership_leaves_the_variable_unframed() {
    let src = r#"
---- MODULE P ----
CONSTANT P
VARIABLE s, t
Init == s \in P
Next == \E x \in s : s' = (s \ {x}) \cup {x + x}
Inv == \A y \in s : y > 0
====
"#;
    let init = lower(src, "Init");
    let next = lower(src, "Next");
    let syms = nixie_tla::lower::Syms::from_names(["P".to_string(), "s".to_string()]);
    let next = nixie_tla::lower::skolemize_with_syms_at(&next, true, &syms);
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    assert!(!frames.universe.contains_key("s"), "{:?}", frames.universe);
}

// ======== a set-valued variable under `v \in S`, `S` a set of sets ========

/// `s \in {{1}, {2, 3}}` says `s` is one of the two sets, so the members it
/// may have are `1`, `2` and `3` – never the two sets themselves. The
/// first reading took `S`'s members for `s`'s, and a universe of sets at
/// the element sort of integers could state no containment obligation
/// (`CigaretteSmokers.tla`'s `dealer \in Offers`, `Offers` a set of sets
/// of ingredients: one of the three universes the `--paranoid` probe
/// could not state).
#[test]
fn a_set_chosen_from_a_set_of_sets_takes_its_members_members() {
    let src = module(
        "Init == s \\in {{1}, {2, 3}}\n         Next == \\/ s' \\in {{}, {2}}\n               \\/ s' = s",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    let ints: Vec<&str> = u
        .iter()
        .filter_map(|e| match e.as_ref() {
            nixie_tla::Kera::Int(i) => Some(i.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(ints, ["1", "2", "3"], "the members of the members: {u:?}");
    assert_eq!(u.len(), 3, "{u:?}");
}

/// The same through the other shapes that read as sets: a union of set
/// literals, a set-valued variable's universe and a filter's base.
#[test]
fn a_set_chosen_through_unions_variables_and_filters_takes_its_members_members() {
    let src = module(
        "Init2 == /\\ t = {{4}, {5}}\n               /\\ s \\in ({{1}} \\union t) \\union {x \\in {{2}, {3}} : x # {}}\n         Next == s' = s",
    );
    let init = lower(&src, "Init2");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into(), "t".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("`s` is framed");
    let mut ints: Vec<&str> = u
        .iter()
        .filter_map(|e| match e.as_ref() {
            nixie_tla::Kera::Int(i) => Some(i.as_str()),
            _ => None,
        })
        .collect();
    ints.sort();
    assert_eq!(ints, ["1", "2", "3", "4", "5"], "{u:?}");
    assert_eq!(u.len(), 5, "{u:?}");
}

/// A member nobody can read as a set – here an unpinned `CONSTANT` among
/// the choices – poisons the variable: the members `s` may take from it
/// are unknown, so no universe is a superset of them.
#[test]
fn a_set_chosen_from_an_unreadable_member_is_unframed() {
    let src = r#"
---- MODULE U ----
CONSTANT T
VARIABLE s, t
Init == s \in {{1}, T}
Next == s' = s
====
"#;
    let init = lower(src, "Init");
    let next = lower(src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    assert!(!frames.universe.contains_key("s"), "{:?}", frames.universe);
}

/// `v \in UNION S` is read one nesting further: the value is one of `S`'s
/// members' members, each of which is a set here.
#[test]
fn a_set_chosen_from_a_union_of_sets_takes_its_members_members() {
    let src = module("Init == s \\in UNION {{{1}, {2}}, {{3}}}\n         Next == s' = s");
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into()],
        max_candidates: 64,
    });
    let u = frames.universe.get("s").expect("framed");
    let mut ints: Vec<&str> = u
        .iter()
        .filter_map(|e| match e.as_ref() {
            nixie_tla::Kera::Int(i) => Some(i.as_str()),
            _ => None,
        })
        .collect();
    ints.sort();
    assert_eq!(ints, ["1", "2", "3"], "{u:?}");
}

/// Through the checker: a quantifier over a variable chosen from a set of
/// sets instantiates over the members' members, so a violating one is
/// found – where the set-shaped candidates stated a membership at no sort.
#[test]
fn a_violating_member_of_a_set_chosen_from_a_set_of_sets_is_found() {
    let src = r#"
---- MODULE De ----
EXTENDS Naturals
VARIABLE dealer
Init == dealer \in {{1}, {-1}}
Next == \/ dealer' \in {{}, {2}}
        \/ dealer' = dealer
Inv == \A x \in dealer : x > 0
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 0 });
}

/// And under `--paranoid` the containment obligation of such a variable is
/// stated – at the element sort, as one native set of integers – and
/// discharged, where it was refused as unstatable.
#[test]
fn the_paranoid_probe_states_and_discharges_a_set_chosen_from_a_set_of_sets() {
    let src = r#"
---- MODULE De ----
EXTENDS Naturals
VARIABLE dealer
Init == dealer \in {{1, 2}, {3}}
Next == \/ dealer' \in {{}, {2}}
        \/ dealer' = dealer
Inv == \A x \in dealer : x > 0
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    bmc.set_paranoid(true);
    assert_eq!(
        bmc.check(2, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(2)
    );
}

/// `Init`'s assignments read each other's variables: `s = t \cup {1}`
/// takes the members `t`'s own assignment in the same formula names. Seeded
/// once against the empty state, `s` took `{1}` alone – the universe missing
/// exactly the members a quantifier over `s@0` would skip, the direction
/// `--paranoid` exists for. `Init` is now walked in every round of the
/// fixpoint.
#[test]
fn init_assignments_read_each_others_variables() {
    let src = module(
        "Init == /\\ t = {4, 5}\n               /\\ s = t \\cup {1}\n         Next == /\\ s' = s\n               /\\ t' = t",
    );
    let init = lower(&src, "Init");
    let next = lower(&src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["s".into(), "t".into()],
        max_candidates: 64,
    });
    let mut ints: Vec<&str> = frames
        .universe
        .get("s")
        .expect("`s` is framed")
        .iter()
        .filter_map(|e| match e.as_ref() {
            nixie_tla::Kera::Int(i) => Some(i.as_str()),
            _ => None,
        })
        .collect();
    ints.sort();
    assert_eq!(ints, ["1", "4", "5"], "{:?}", frames.universe);
}

/// Through the checker, under `--paranoid`: the obligation `s@0 \subseteq
/// U_s` is stated and discharged where the seeded universe had it
/// falsified.
#[test]
fn the_paranoid_probe_discharges_an_init_that_reads_another_variable() {
    let src = r#"
---- MODULE Seed ----
EXTENDS Naturals
VARIABLE s, t
Init == /\ t = {4, 5}
        /\ s = t \cup {1}
Next == /\ s' = s
        /\ t' = t
Inv == \A x \in s : x > 0
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    bmc.set_paranoid(true);
    assert_eq!(
        bmc.check(1, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(1)
    );
}

/// A universe element that reads a state variable is the value it had in the
/// pre-state of the transition that wrote it, and it is read at every
/// earlier step: `t' = t \cup {x}` with `x` counting up puts `0` and `1` in
/// `t` by step 2.
///
/// Read only at the step a quantifier is evaluated, the element named `x@2 =
/// 2` – never a member of `t@2 = {0, 1}` – and `~(t \subseteq {0})` was
/// refuted: a false "no violation", where Apalache reports the invariant
/// violated in state 2.
#[test]
fn an_element_written_from_the_pre_state_is_read_at_its_step() {
    let src = r"
---- MODULE PreState ----
EXTENDS Naturals
VARIABLES t, x
Init == t = {} /\ x = 0
Next == t' = t \cup {x} /\ x' = x + 1
Inv == t \subseteq {0}
====
";
    assert_eq!(claim(src, "Inv"), Outcome::Violation { step: 2 });
}

/// The same with the element computed from the set itself: whatever else the
/// check may answer, it must never claim the bound clean – `t` is `{1}` at
/// step 1.
#[test]
fn an_element_computed_from_the_set_never_hides_a_member() {
    let src = r"
---- MODULE SelfCard ----
EXTENDS Naturals, FiniteSets
VARIABLE t
Init == t = {}
Next == t' = t \cup {Cardinality(t) + 1}
Inv == t \subseteq {}
====
";
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    let got = bmc.check(2, &mut tm);
    assert!(
        !matches!(got, Ok(Outcome::NoViolationWithin(_))),
        "a member of `t` was hidden: {got:?}"
    );
}

/// `t = {}` with `~(t \subseteq {0})`, and its spelled-out forms, are refuted
/// (issue #184): the membership of the Skolem witness of the negated
/// universal gets the set axioms its bound form had, so `t = {}` says the
/// witness is not in `t`.
#[test]
fn an_empty_set_is_a_subset_of_anything() {
    let src = r"
---- MODULE EmptySub ----
EXTENDS Naturals
VARIABLE t
Init == t = {}
Next == UNCHANGED t
InvA == t \subseteq {0}
InvB == \A x \in t : x = 0
InvC == t \subseteq {0, 1}
InvD == t \subseteq {0} /\ t # {7}
InvE == (\A x \in t : x = 0) \/ t = {7}
====
";
    // `InvD` and `InvE` put the universal beside another conjunct or
    // disjunct: its negation sits behind a connective in the query.
    for inv in ["InvA", "InvB", "InvC", "InvD", "InvE"] {
        assert_eq!(claim(src, inv), Outcome::NoViolationWithin(2), "{inv}");
    }
}

/// A **function into sets** has a range universe: the members every
/// `msgs[a]` may hold, closed under the assignments as a set variable's is
/// (`mis.tla`'s `msgs: A -> Set(MESSAGE)`). `Init` gives the empty set and
/// the transition adds `7` at key 1; the universe is `7`, and the domain's
/// keys are `1, 2` as before.
#[test]
fn a_function_into_sets_has_a_range_universe() {
    let src = r#"
---- MODULE IntoSets ----
EXTENDS Naturals
\* @type: Int -> Set(Int);
VARIABLE msgs
Init == msgs = [n \in {1, 2} |-> {}]
Next == msgs' = [msgs EXCEPT ![1] = msgs[1] \cup {7}]
====
"#;
    let init = lower(src, "Init");
    let next = lower(src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: vec!["msgs".into()],
        range_vars: vec!["msgs".into()],
        init: &init,
        next: &next,
        set_vars: Vec::new(),
        max_candidates: 64,
    });
    assert!(
        frames
            .fun_universe
            .get("msgs")
            .is_some_and(|k| k.len() == 2),
        "the keys of the domain: {frames:?}"
    );
    let range = frames
        .range_universe
        .get("msgs")
        .unwrap_or_else(|| panic!("no range universe: {frames:?}"));
    assert_eq!(range.len(), 1, "{range:?}");
    assert!(format!("{:?}", range[0]).contains("\"7\""), "{range:?}");
}

/// A read `msgs[a]` of a function into sets is enumerated over the range
/// universe, guarded by membership in the real read: a quantifier over it
/// instantiates, and the guard keeps the reading exact – a member the
/// transition adds is found by the invariant, and one it never adds is not.
#[test]
fn a_read_of_a_function_into_sets_instantiates() {
    let src = r#"
---- MODULE IntoSets ----
EXTENDS Naturals, FiniteSets
\* @type: Int -> Set(Int);
VARIABLE msgs
Init == msgs = [n \in {1, 2} |-> {}]
Next == msgs' = [msgs EXCEPT ![1] = msgs[1] \cup {7}]
Inv == \A x \in msgs[1] : x = 7
BadInv == \A x \in msgs[1] : x # 7
AtTwo == \A x \in msgs[2] : x = 7
====
"#;
    assert_eq!(claim(src, "Inv"), Outcome::NoViolationWithin(2));
    assert_eq!(claim(src, "BadInv"), Outcome::Violation { step: 1 });
    assert_eq!(claim(src, "AtTwo"), Outcome::NoViolationWithin(2));
}

/// `msgs \in [D -> SUBSET B]` reads its range from the codomain, and a
/// subset bound over a read covers its own members by the read's universe
/// (`Fix365_ExistsSubset2.tla`): `X \subseteq msgs[2]` under `SUBSET` adds
/// nothing the universe lacks.
#[test]
fn a_subset_of_a_read_is_covered_by_the_range() {
    let src = r#"
---- MODULE Subsets ----
EXTENDS Naturals, FiniteSets
\* @type: Int -> Set(Str);
VARIABLE msgs
Init == msgs \in [{1, 2} -> SUBSET {"a", "b", "c"}]
Next == \E X \in (SUBSET msgs[2]) : msgs' = [msgs EXCEPT ![2] = X]
Inv == \A x \in msgs[2] : x \in {"a", "b", "c"}
BadInv == msgs[2] \subseteq {"a"}
====
"#;
    // Encodes, where it declined as "a set-valued term with no candidate
    // list" – and the solver's answer on a powerset of a read is its own
    // `Unknown` at present (the successor query over eight guarded
    // subsets), never a decline. The violation is found.
    let inv = claim(src, "Inv");
    assert!(
        matches!(inv, Outcome::NoViolationWithin(2) | Outcome::Unknown(_)),
        "{inv:?}"
    );
    // The violation is in the initial state (`msgs[2] = {"b"}`), and it
    // replays: `msgs` decodes as the tuple it equals, and the evaluator
    // decides `\in [D -> SUBSET B]` structurally, a tuple as the function
    // on `1..n` it is. (It was `Unknown` while the evaluator refused a
    // tuple there.)
    assert_eq!(claim(src, "BadInv"), Outcome::Violation { step: 0 });
}

// ======== a universe that is not a fixpoint frames nothing ========

/// `x' = x \cup {m + 1}` under `\E m \in x` grows the universe by one a
/// round, for as long as the budget allows: no round ends it. A universe
/// still growing when the rounds are capped is not a fixpoint, and handing
/// it out would let a quantifier over `x` skip every member past it.
#[test]
fn a_universe_still_growing_at_the_round_cap_is_not_a_frame() {
    let src = r#"
---- MODULE Grow ----
VARIABLE x
Init == x = {1}
Next == \E m \in x : x' = x \cup {m + 1}
====
"#;
    let init = lower(src, "Init");
    let next = lower(src, "Next");
    let frames = frames::analyze(&Input {
        fun_vars: Vec::new(),
        range_vars: Vec::new(),
        init: &init,
        next: &next,
        set_vars: vec!["x".into()],
        max_candidates: 64,
    });
    assert!(!frames.universe.contains_key("x"), "{:?}", frames.universe);
}

/// A bounded universe must not read as a proof: with `x` reaching `6` at the
/// fifth step, `\A m \in x : m <= 5` is false, and read over `1..5` alone it
/// looked inductive at `k = 1` – an unbounded `NoError` for a violated
/// invariant. With no frame the quantifier has no candidates, and the
/// checker declines rather than proves.
#[test]
fn a_quantifier_over_an_ever_growing_set_is_never_proved() {
    let src = r#"
---- MODULE Grow ----
VARIABLE x
Init == x = {1}
Next == \E m \in x : x' = x \cup {m + 1}
Inv == \A m \in x : m <= 5
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    let out = bmc.check(8, &mut tm).expect("checks");
    match out {
        Outcome::Violation { .. } => {}
        Outcome::NoViolationWithin(k) => {
            assert!(
                bmc.induction_proof().is_none(),
                "an unbounded proof over a frame that is not a fixpoint, within {k}"
            );
            // Within the bound the violation is at step 5: a bounded "no
            // violation" is wrong here too.
            panic!("the violation at step 5 was not found within {k}");
        }
        other => assert_ne!(other, Outcome::ExecutionsTooShort, "{other:?}"),
    }
}
