//! Reading a `SPECIFICATION` formula for its safety fragment (issue #46).
//!
//! `SPECIFICATION Spec` is how most TLC configurations name the system, and
//! until this decomposition existed every one of them was refused. These pin
//! what is accepted – the canonical `Init /\ [][Next]_vars`, in either order,
//! through nested conjunctions and temporal-level abbreviations – and, as
//! important, that every clause the bounded checker cannot preserve is
//! **named** in the refusal: a dropped fairness conjunct invents liveness
//! counterexamples, and a dropped `[]P` checks a weaker property.

use nixie_tla_syntax::{
    BehaviorFormError, Level, Loader, RoleSource, SafetyForm, UnsupportedClause, check_spec,
    parse_file, safety_form, visible_definition,
};
use std::path::PathBuf;

/// A single parsed module, as a spec with nothing followed.
fn single(src: &str) -> nixie_tla_syntax::LoadedSpec {
    nixie_tla_syntax::LoadedSpec::single(parse_file(src).expect("parses"))
}

/// Decompose `name` in a one-module spec, with its levels checked as a spec.
fn form<'s>(
    spec: &'s nixie_tla_syntax::LoadedSpec,
    name: &str,
) -> Result<SafetyForm<'s>, BehaviorFormError> {
    let module = spec.root_module().expect("a root module");
    safety_form(spec, module, &check_spec(spec), name)
}

/// The two names a decomposition yields, when both roles are names.
fn named<'a, 'm>(form: &'a SafetyForm<'m>) -> (&'a str, &'a str) {
    (
        form.init_name().expect("the initial predicate is one name"),
        form.next_name().expect("the action is a name"),
    )
}

const CONFIG: &str = r"
------------------------------ MODULE Config -------------------------------------------
EXTENDS Integers
VARIABLE x
Init  == x = 0
Init2 == x = 2
Next  == UNCHANGED x
Next2 == x' = x + 2
Spec  == Init /\ [][Next]_x
Spec2 == Init2 /\ [][Next2]_x
Spec3 == [][Next2]_x /\ Init2
Spec4 == (Init2 /\ [][Next2]_x) /\ WF_x(Next2)
Spec5 == Init2 /\ ([][Next2]_x /\ SF_x(Next2))
Spec6 == /\ Init2
         /\ [][Next2]_x
Spec7 == /\ [][Next2]_x
         /\ Init2
SpecA == Init2
SpecB == [][Next2]_x
SpecC == Init2 /\ [](x > 0)
SpecD == Init2 /\ [][x' = x + 1]_x
SpecE == Init2 /\ [][Next2]_x /\ [][Next]_x
SpecF == Init2 /\ Init /\ [][Next2]_x
SpecG == Init2 /\ [][Next2]_x /\ (x' # x)
SpecH == Init2 /\ Safety
SpecI == Init2 /\ Progress
Safety == [][Next2]_x
Progress == WF_x(Next2)
SpecJ == Init2 /\ <>(x > 0)
SpecK == Init2 /\ ((x > 0) ~> (x > 1))
SpecL == Init2 /\ [][Next2]_<<x>>
SpecM == Init2 /\ [][Next2]_x /\ \EE y \in Int : [](x = y)
SpecN(n) == Init2 /\ [][Next2]_x
====
";

// ======== the canonical form ========

#[test]
fn the_canonical_form_yields_init_and_next_by_name() {
    let spec = single(CONFIG);
    assert_eq!(
        named(&form(&spec, "Spec").expect("decomposes")),
        ("Init", "Next")
    );
    // The names need not be `Init`/`Next`: they are whatever the formula says.
    assert_eq!(
        named(&form(&spec, "Spec2").expect("decomposes")),
        ("Init2", "Next2")
    );
}

/// The subscript is not consulted: `vars == <<a, b>>` or the tuple written
/// inline are the same `[Next]_vars`, and a stuttering step adds no state
/// whatever the subscript lists (see the module docs).
#[test]
fn the_subscript_may_be_a_tuple_written_inline() {
    let spec = single(CONFIG);
    assert_eq!(
        named(&form(&spec, "SpecL").expect("decomposes")),
        ("Init2", "Next2")
    );
}

/// Apalache accepts the two conjuncts in either order, and so does this.
#[test]
fn the_order_of_the_two_conjuncts_does_not_matter() {
    let spec = single(CONFIG);
    assert_eq!(
        named(&form(&spec, "Spec3").expect("decomposes")),
        ("Init2", "Next2")
    );
}

/// Apalache's own integration cells are exactly these shapes: `flattenAnds`
/// before matching. Parentheses and bulleted lists are flattened here too.
#[test]
fn nested_conjunctions_are_flattened() {
    let spec = single(CONFIG);
    for name in ["Spec6", "Spec7"] {
        assert_eq!(
            named(&form(&spec, name).unwrap_or_else(|e| panic!("{name}: {e}"))),
            ("Init2", "Next2"),
            "{name}"
        );
    }
}

/// `Spec == Init /\ Safety`, with `Safety == [][Next]_vars`: a state-level
/// name is an initial predicate, a temporal-level one is descended into, as
/// TLC's `processConfigSpec` does. `Progress == WF_x(Next2)` behind the same
/// shape is found too – the abbreviation cannot hide a fairness clause.
#[test]
fn a_temporal_level_abbreviation_is_descended_into() {
    let spec = single(CONFIG);
    assert_eq!(
        named(&form(&spec, "SpecH").expect("decomposes")),
        ("Init2", "Next2")
    );
    let src = CONFIG.replace(
        "SpecH == Init2 /\\ Safety",
        "SpecH == Init2 /\\ Safety\nSpecH2 == Init2 /\\ Safety /\\ Progress\nSpecH3 == Init2 /\\ Progress",
    );
    let spec = single(&src);
    let f = form(&spec, "SpecH2").expect("decomposes");
    assert_eq!(named(&f), ("Init2", "Next2"));
    // The abbreviation cannot hide it: the clause is reported as if written.
    assert_eq!(f.fairness.len(), 1);
    assert!(f.fairness[0].weak && !f.fairness[0].quantified);
    assert_eq!(f.fairness[0].rendered, "WF_x(Next2)");
    // Fairness on its own is no transition to unroll.
    assert!(matches!(
        form(&spec, "SpecH3"),
        Err(BehaviorFormError::NoSafetyPair {
            missing: "`[][Next]_vars` conjunct",
            ..
        })
    ));
}

// ======== fairness: reported, not assumed ========

/// Fairness: weak and strong, each rendered and located, and the two roles
/// still returned. A bounded invariant check gives the same answers with the
/// clause set aside – it removes no state from any finite prefix – so the
/// decomposition reports it and leaves the decision to the caller.
#[test]
fn fairness_is_reported_with_the_roles() {
    let spec = single(CONFIG);
    for (name, weak, rendered) in [
        ("Spec4", true, "WF_x(Next2)"),
        ("Spec5", false, "SF_x(Next2)"),
    ] {
        let form = form(&spec, name).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(named(&form), ("Init2", "Next2"), "{name}");
        assert_eq!(form.fairness.len(), 1, "{name}");
        let c = &form.fairness[0];
        assert_eq!(
            (c.weak, c.quantified, c.rendered.as_str()),
            (weak, false, rendered),
            "{name}"
        );
        // The clause is where the definition wrote it.
        assert!(
            c.span.start.line > 10 && c.span.end.line < 40,
            "{name}: {}",
            c.span
        );
    }
}

/// The per-process idiom: `\A self \in Node : WF_vars(node(self))`, alone
/// or as a bulleted list behind a definition. TLC treats each exactly as a
/// fairness conjunct, and so does this.
#[test]
fn quantified_fairness_is_reported_too() {
    let src = r"
---- MODULE Q ----
VARIABLE x
Node == {1, 2}
Init == x = 0
A(self) == x' = x
Next == \E p \in Node : A(p)
Fairness ==
  /\ \A p \in Node : WF_vars(A(p))
  /\ \A p \in Node : SF_vars(A(p))
Spec1 == Init /\ [][Next]_x /\ \A p \in Node : WF_x(A(p))
Spec2 == /\ Init
         /\ [][Next]_x
         /\ Fairness
Spec3 == Init /\ [][Next]_x /\ \A p \in Node : x' = x
====
";
    let spec = single(src);
    let f = form(&spec, "Spec1").expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    let f = form(&spec, "Spec2").expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    assert_eq!(
        f.fairness.len(),
        2,
        "through the abbreviation, in source order"
    );
    assert!((f.fairness[0].weak, f.fairness[0].quantified) == (true, true));
    assert!((f.fairness[1].weak, f.fairness[1].quantified) == (false, true));
    assert_eq!(f.fairness[0].rendered, r"\A … : WF_vars(A(p))");
    // A universal quantifier that is not fairness is a temporal clause of
    // another kind: refused by name.
    match form(&spec, "Spec3") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert_eq!(rendered, r"\A … : x' = x");
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_temporal_safety_clause_is_reported() {
    let spec = single(CONFIG);
    match form(&spec, "SpecC") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert_eq!(rendered, "[](x > 0)");
        }
        other => panic!("{other:?}"),
    }
    // Eventuality, leads-to and a temporal quantifier: each changes the set
    // of behaviours, each is named.
    for (name, rendered) in [
        ("SpecJ", "<>(x > 0)"),
        ("SpecK", "(x > 0) ~> (x > 1)"),
        ("SpecM", r"\EE … : [](x = y)"),
    ] {
        match form(&spec, name) {
            Err(BehaviorFormError::Unsupported(UnsupportedClause::Other {
                rendered: r, ..
            })) => assert_eq!(r, rendered, "{name}"),
            other => panic!("{name}: {other:?}"),
        }
    }
}

/// An action-level conjunct is not a transition relation and not an initial
/// predicate; TLC refuses it as well (`TLC_CANT_HANDLE_CONJUNCT`).
#[test]
fn an_action_level_conjunct_is_reported() {
    let spec = single(CONFIG);
    match form(&spec, "SpecG") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert_eq!(rendered, "x' /= x");
        }
        other => panic!("{other:?}"),
    }
}

/// The action inside the brackets need not be a definition name: TLC takes
/// whatever stands there as the next-state predicate, and so does this – the
/// formula itself is the role.
#[test]
fn an_inline_next_state_action_is_the_role() {
    let spec = single(CONFIG);
    let f = form(&spec, "SpecD").expect("decomposes");
    assert_eq!(f.init_name(), Some("Init2"));
    assert!(f.next_name().is_none());
    match &f.next {
        RoleSource::Expr { expr, home, .. } => {
            assert_eq!(nixie_tla_syntax::behavior::brief(expr), "x' = x + 1");
            assert_eq!(home.name.name, "Config");
        }
        RoleSource::Name { .. } => panic!("not a name"),
    }
    assert!(std::ptr::eq(f.home(), f.next.home()));
}

/// Several state-level conjuncts are several initial predicates, conjoined –
/// TLC's reading (`Spec == x = TRUE /\ Init /\ [][Next]_x`); Apalache wants
/// exactly one name and refuses the rest. One of them may be a formula.
#[test]
fn several_state_level_conjuncts_are_conjoined() {
    let spec = single(CONFIG);
    let f = form(&spec, "SpecF").expect("decomposes");
    let names: Vec<&str> = f
        .init
        .iter()
        .map(|r| match r {
            RoleSource::Name { name, .. } => name.as_str(),
            RoleSource::Expr { .. } => panic!("names"),
        })
        .collect();
    assert_eq!(names, ["Init2", "Init"]);
    assert_eq!(f.next_name(), Some("Next2"));
    let src = CONFIG.replace(
        "SpecN(n) ==",
        "SpecO == x = 2 /\\ Init2 /\\ [][Next2]_x\nSpecN(n) ==",
    );
    let spec = single(&src);
    let f = form(&spec, "SpecO").expect("decomposes");
    assert_eq!(f.init.len(), 2);
    assert!(matches!(&f.init[0], RoleSource::Expr { .. }));
    assert!(matches!(&f.init[1], RoleSource::Name { .. }));
}

/// Two next-state relations do not say which one the other's states come
/// from; TLC refuses the second, naming the one already taken.
#[test]
fn a_second_next_state_relation_is_reported() {
    let spec = single(CONFIG);
    assert!(matches!(
        form(&spec, "SpecE"),
        Err(BehaviorFormError::Unsupported(
            UnsupportedClause::TwoNextState {
                first,
                ..
            }
        )) if first == "`Next2`"
    ));
}

/// A formula with no transition, or no initial predicate, is not a safety
/// specification a bounded check can unroll.
#[test]
fn a_formula_without_the_pair_is_reported() {
    let spec = single(CONFIG);
    assert!(matches!(
        form(&spec, "SpecA"),
        Err(BehaviorFormError::NoSafetyPair {
            missing: "`[][Next]_vars` conjunct",
            ..
        })
    ));
    assert!(matches!(
        form(&spec, "SpecB"),
        Err(BehaviorFormError::NoSafetyPair {
            missing: "state-level conjunct to unroll from",
            ..
        })
    ));
    let msg = form(&spec, "SpecA").expect_err("refused").to_string();
    assert!(
        msg.contains("the supported form is `Init /\\ [][Next]_vars`"),
        "{msg}"
    );
}

#[test]
fn a_missing_or_parametrized_definition_is_reported() {
    let spec = single(CONFIG);
    assert_eq!(
        form(&spec, "Nope"),
        Err(BehaviorFormError::NoSuchDefinition("Nope".into()))
    );
    assert_eq!(
        form(&spec, "SpecN"),
        Err(BehaviorFormError::HasParameters {
            name: "SpecN".into(),
            arity: 1
        })
    );
    assert!(
        form(&spec, "x").is_err(),
        "a VARIABLE is not a behaviour spec"
    );
}

// ======== where the formula may live ========

/// A scratch directory holding a set of modules, removed on drop.
struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "nixie-tla-behavior-{tag}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("scratch dir");
        for (name, body) in files {
            std::fs::write(dir.join(name), body).expect("write module");
        }
        Self(dir)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const BASE: &str = "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                    ActionInv == x' >= x\nSpec == Init /\\ [][Next]_x\n====\n";

/// The Toolbox's model-file shape: `MC.tla` EXTENDS the specification and
/// `MC.cfg` says `SPECIFICATION Spec`. The formula, the initial predicate and
/// the action all live in the extended module, and all three resolve.
#[test]
fn a_specification_defined_in_an_extended_module_resolves() {
    let s = Scratch::new(
        "extends",
        &[
            ("Base.tla", BASE),
            (
                "MC.tla",
                "---- MODULE MC ----\nEXTENDS Base, TLC\nCONSTANT N\nASSUME N \\in Nat\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("MC.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let form = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(named(&form), ("Init", "Next"));
    assert_eq!(form.home().name.name, "Base");
    // And the roles the decomposition names are themselves visible.
    let init = visible_definition(&spec, root, "Init").expect("Init is visible");
    assert_eq!(init.module.name.name, "Base");
    assert!(init.params.is_empty());
    assert_eq!(
        visible_definition(&spec, root, "N"),
        None,
        "a CONSTANT is not a definition"
    );
}

/// The Toolbox's generated model files: `spec_146427254083041000 == Spec`, a
/// bare abbreviation in the model of a temporal formula defined in the
/// extended module – with fairness behind it. The abbreviation is seen
/// through, and the fairness reported: a level read in the model module's
/// own report would not know `Spec` at all.
#[test]
fn an_abbreviation_of_an_extended_temporal_definition_is_seen_through() {
    let s = Scratch::new(
        "abbrev",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                 Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n====\n",
            ),
            (
                "MC.tla",
                "---- MODULE MC ----\nEXTENDS Base\nspec_146427254083041000 ==\nSpec\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("MC.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let f = safety_form(&spec, root, &check_spec(&spec), "spec_146427254083041000")
        .expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    assert_eq!(f.home().name.name, "Base");
    assert_eq!(f.fairness.len(), 1);
    assert_eq!(f.fairness[0].rendered, "WF_x(Next)");
}

/// Fairness reached through a named instance (mitos's `Ancestors`: `K ==
/// INSTANCE Kernel WITH th <- k_th, …`, `Fairness == K!Fairness /\
/// WF_vars(Finish)`). The member is temporal-level where it is defined and
/// nothing but fairness, so it is a fairness conjunct of the formula: reported
/// as the node `K!Fairness` itself, in the module that writes it, for the
/// checker to lower through the instance. A temporal member that is anything
/// else is declined as a role is.
#[test]
fn fairness_reached_through_a_named_instance_is_a_fairness_clause() {
    let s = Scratch::new(
        "named-instance-fairness",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                 Step == x' = x\nFairness == WF_x(Next) /\\ SF_x(Step)\n\
                 Liveness == [](x >= 0)\nSpec == Init /\\ [][Next]_x /\\ Fairness\n====\n",
            ),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE y\nK == INSTANCE Base WITH x <- y\n\
                 Init == y = 0\nNext == y' = y + 1\nFinish == y' = y\nvars == <<y>>\n\
                 Fairness == K!Fairness /\\ WF_vars(Finish)\n\
                 Spec == Init /\\ [][Next]_vars /\\ Fairness\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let f = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    let rendered: Vec<&str> = f.fairness.iter().map(|c| c.rendered.as_str()).collect();
    assert_eq!(rendered, ["K!Fairness", "WF_vars(Finish)"]);
    // The clause as written, where it is written; and not every `WF` in it
    // is weak: `SF_x(Step)` is in `Base`'s.
    assert_eq!(f.fairness[0].home.name.name, "M");
    assert!(!f.fairness[0].weak);
    // The member behind a bare abbreviation alone (`Fairness == K!Fairness`
    // and nothing else in it): the report reads the abbreviation as
    // constant-level, since it cannot resolve `K!Fairness` – a lower bound,
    // and the definition is classified by the member's own level.
    let s = Scratch::new(
        "named-instance-fairness-alone",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                 Step == x' = x\nFairness == WF_x(Next)\n====\n",
            ),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE y\nK == INSTANCE Base WITH x <- y\n\
                 Init == y = 0\nNext == y' = y + 1\nvars == <<y>>\nFairness == K!Fairness\n\
                 Spec == Init /\\ [][Next]_vars /\\ Fairness\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let f = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    assert!(
        f.init.is_empty() || f.init.len() == 1,
        "no temporal clause taken for an initial predicate"
    );
    let rendered: Vec<&str> = f.fairness.iter().map(|c| c.rendered.as_str()).collect();
    assert_eq!(rendered, ["K!Fairness"]);
    // A temporal member that is neither fairness nor a behaviour formula: what
    // it holds is declined, with the instance it was read through.
    let s = Scratch::new(
        "named-instance-liveness",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                 Liveness == [](x >= 0)\n====\n",
            ),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE y\nK == INSTANCE Base WITH x <- y\n\
                 Init == y = 0\nNext == y' = y + 1\nvars == <<y>>\n\
                 Spec == Init /\\ [][Next]_vars /\\ K!Liveness\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    match safety_form(&spec, root, &check_spec(&spec), "Spec") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert_eq!(rendered, "[](x >= 0) (read through `K`)");
        }
        other => panic!("{other:?}"),
    }
}

/// `MC.tla` instantiating the specification without naming it, which makes
/// its members visible unprefixed – `tlaplus-examples`' own model files.
#[test]
fn a_specification_visible_through_an_open_instance_resolves() {
    let s = Scratch::new(
        "instance",
        &[
            ("Base.tla", BASE),
            (
                "MC.tla",
                "---- MODULE MC ----\nVARIABLE x\nINSTANCE Base WITH x <- x\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("MC.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let form = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(named(&form), ("Init", "Next"));
    assert_eq!(form.home().name.name, "Base");
    // The root's own definition of the same name wins, as it does in TLA+.
    let s = Scratch::new(
        "shadow",
        &[
            ("Base.tla", BASE),
            (
                "MC.tla",
                "---- MODULE MC ----\nEXTENDS Base\nInit == x = 1\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("MC.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let init = visible_definition(&spec, root, "Init").expect("visible");
    assert_eq!(init.module.name.name, "MC");
    assert_eq!(
        visible_definition(&spec, root, "Next").map(|d| d.module.name.name.as_str()),
        Some("Base")
    );
}

/// A behaviour formula reached through a named instance (a
/// composition's `Y == INSTANCE M WITH k <- y_k, …`, `Spec == Y!Spec`):
/// its conjuncts are classified in the instanced module, each read through
/// the instance – the roles as `Y!Init`, `Y!Next`, lowered by the checker
/// under the substitution. A parameterised instance's member is still
/// declined: there is no one substitution to read it through.
#[test]
fn a_behaviour_formula_reached_through_a_named_instance_is_read_through_it() {
    let s = Scratch::new(
        "named-instance",
        &[
            ("Base.tla", BASE),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE x\nI == INSTANCE Base WITH x <- x\n\
                 Spec == I!Spec\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let f = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    assert_eq!(f.through(), ["I"]);
    assert_eq!(f.init[0].through(), ["I"]);
    assert_eq!(f.next.through(), ["I"]);
    assert_eq!(f.home().name.name, "Base");
    assert_eq!(f.init[0].describe(), "I!Init");
    assert_eq!(f.next.describe(), "I!Next");
    // The fairness of the instanced formula: a clause read through the
    // instance too.
    let s = Scratch::new(
        "named-instance-fair",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                 Fairness == WF_x(Next)\nSpec == Init /\\ [][Next]_x /\\ Fairness\n====\n",
            ),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE y\nI == INSTANCE Base WITH x <- y\n\
                 Spec == I!Spec\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    let f = safety_form(&spec, root, &check_spec(&spec), "Spec").expect("decomposes");
    assert_eq!(f.fairness.len(), 1);
    assert_eq!(f.fairness[0].rendered, "WF_x(Next)");
    assert_eq!(f.fairness[0].home.name.name, "Base");
    assert_eq!(f.fairness[0].through, ["I"]);
    // A parameterised instance's member, as Apalache's own test61 has it
    // (`ISpec == IM(y)!Spec`): the same refusal, with the application.
    let s = Scratch::new(
        "named-instance-args",
        &[
            ("Base.tla", BASE),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE x, y\nIM(p) == INSTANCE Base WITH x <- p\n\
                 ISpec == IM(y)!Spec\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let root = spec.root_module().expect("root");
    match safety_form(&spec, root, &check_spec(&spec), "ISpec") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert_eq!(rendered, "IM(y)!Spec");
        }
        other => panic!("{other:?}"),
    }
}

/// `extends_closure` is dependency-first with the module itself last, so a
/// builder that registers in order gets TLA+'s shadowing for free.
#[test]
fn the_extends_closure_is_dependency_first() {
    let s = Scratch::new(
        "closure",
        &[
            ("A.tla", "---- MODULE A ----\nG == 1\n====\n"),
            ("B.tla", "---- MODULE B ----\nEXTENDS A\nH == 2\n====\n"),
            ("C.tla", "---- MODULE C ----\nEXTENDS A\nK == 3\n====\n"),
            ("Top.tla", "---- MODULE Top ----\nEXTENDS B, C\n====\n"),
        ],
    );
    let spec = Loader::new().load(&s.path("Top.tla")).expect("loads");
    let top = spec.root_module().expect("root");
    let order: Vec<&str> = nixie_tla_syntax::extends_closure(&spec, top)
        .iter()
        .map(|m| m.name.name.as_str())
        .collect();
    assert_eq!(order.len(), 4);
    assert_eq!(order.last(), Some(&"Top"));
    let pos = |n: &str| order.iter().position(|x| *x == n).expect("in the closure");
    assert!(pos("A") < pos("B") && pos("B") < pos("Top"));
    assert!(pos("A") < pos("C") && pos("C") < pos("Top"));
}

// ======== the brief renderer ========

#[test]
fn brief_renders_the_shapes_a_diagnostic_needs() {
    let spec = single(CONFIG);
    let module = spec.root_module().expect("root");
    let body = |name: &str| {
        module
            .units
            .iter()
            .find_map(|u| match &u.kind {
                nixie_tla_syntax::UnitKind::OpDef {
                    name: n,
                    body,
                    params,
                    ..
                } if n.name == name && params.is_empty() => Some(body),
                _ => None,
            })
            .unwrap_or_else(|| panic!("no definition {name}"))
    };
    assert_eq!(
        nixie_tla_syntax::behavior::brief(body("Spec")),
        "Init /\\ [][Next]_x"
    );
    assert_eq!(
        nixie_tla_syntax::behavior::brief(body("Spec4")),
        "(Init2 /\\ [][Next2]_x) /\\ WF_x(Next2)"
    );
    assert_eq!(
        nixie_tla_syntax::behavior::brief(body("Spec6")),
        "(Init2 /\\ [][Next2]_x)"
    );
    assert_eq!(
        nixie_tla_syntax::behavior::brief(body("SpecK")),
        r"Init2 /\ ((x > 0) ~> (x > 1))"
    );
    assert_eq!(
        nixie_tla_syntax::behavior::brief(body("SpecD")),
        r"Init2 /\ [][x' = x + 1]_x"
    );
    // A level report that could not be established is not a refusal.
    assert_eq!(
        check_spec(&spec)[0].1.trusted_level_of("Spec"),
        Some(Level::Temporal)
    );
}

/// A fairness conjunct guarded by a constant (`Fair => WF_x(A)`), the shape
/// a configuration uses to switch fairness on and off. Read under the
/// configuration's constants it is the fairness or nothing; read with none
/// it is still refused by name.
const GUARDED: &str = r"
------------------------------ MODULE Guarded -------------------------------------------
EXTENDS Integers
CONSTANTS Fair, Strong, Open
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Fairness == /\ WF_x(Next)
            /\ Fair => SF_x(Next)
Spec  == Init /\ [][Next]_x /\ Fairness
SpecN == Init /\ [][Next]_x /\ (~Fair /\ Strong => \A i \in {1, 2} : WF_x(Next))
SpecI == Init /\ [][Next]_x /\ IF Fair THEN SF_x(Next) ELSE WF_x(Next)
SpecO == Init /\ [][Next]_x /\ (Open => SF_x(Next))
SpecT == Init /\ [][Next]_x /\ (Fair => [](x >= 0))
========================================================================================
";

/// [`form`], under the configuration's boolean constants.
fn form_under<'s>(
    spec: &'s nixie_tla_syntax::LoadedSpec,
    name: &str,
    constants: &[(&str, bool)],
) -> Result<SafetyForm<'s>, BehaviorFormError> {
    let module = spec.root_module().expect("a root module");
    let constant = |n: &str| constants.iter().find(|(c, _)| *c == n).map(|(_, b)| *b);
    nixie_tla_syntax::safety_form_under(spec, module, &check_spec(spec), name, &constant)
}

#[test]
fn a_constant_guard_the_configuration_sets_true_keeps_its_fairness() {
    let spec = single(GUARDED);
    let f = form_under(&spec, "Spec", &[("Fair", true)]).expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    let weak: Vec<bool> = f.fairness.iter().map(|c| c.weak).collect();
    assert_eq!(weak, vec![true, false], "WF and the guarded SF, in order");
    assert_eq!(f.settled.len(), 1);
    assert!(f.settled[0].holds);
}

#[test]
fn a_constant_guard_the_configuration_sets_false_adds_nothing() {
    let spec = single(GUARDED);
    let f = form_under(&spec, "Spec", &[("Fair", false)]).expect("decomposes");
    let weak: Vec<bool> = f.fairness.iter().map(|c| c.weak).collect();
    assert_eq!(weak, vec![true], "only the unguarded WF");
    assert_eq!(f.settled.len(), 1);
    assert!(!f.settled[0].holds);
}

#[test]
fn a_guard_is_a_formula_of_constants() {
    let spec = single(GUARDED);
    // `~Fair /\ Strong`: true only for Fair = FALSE, Strong = TRUE.
    let on = form_under(&spec, "SpecN", &[("Fair", false), ("Strong", true)]).expect("on");
    assert_eq!(on.fairness.len(), 1);
    assert!(on.fairness[0].quantified);
    let off = form_under(&spec, "SpecN", &[("Fair", true), ("Strong", true)]).expect("off");
    assert!(off.fairness.is_empty());
    // An IF over a constant is the branch it selects.
    let i = form_under(&spec, "SpecI", &[("Fair", true)]).expect("if");
    assert_eq!(
        i.fairness.iter().map(|c| c.weak).collect::<Vec<_>>(),
        [false]
    );
    let i = form_under(&spec, "SpecI", &[("Fair", false)]).expect("else");
    assert_eq!(
        i.fairness.iter().map(|c| c.weak).collect::<Vec<_>>(),
        [true]
    );
}

#[test]
fn a_guard_the_configuration_leaves_open_is_still_refused_by_name() {
    let spec = single(GUARDED);
    // No constants at all: the old reading.
    match form(&spec, "Spec") {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert!(rendered.contains("Fair"), "{rendered}");
        }
        other => panic!("expected the guarded clause refused, got {other:?}"),
    }
    // `Open` has no value in the configuration.
    assert!(matches!(
        form_under(&spec, "SpecO", &[("Fair", true)]),
        Err(BehaviorFormError::Unsupported(
            UnsupportedClause::Other { .. }
        ))
    ));
}

#[test]
fn what_a_true_guard_leaves_is_classified_like_any_conjunct() {
    // `Fair => [](x >= 0)` with Fair true is `[](x >= 0)`: a temporal
    // safety clause, refused by name – the guard does not launder it.
    let spec = single(GUARDED);
    match form_under(&spec, "SpecT", &[("Fair", true)]) {
        Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
            assert!(rendered.contains("[]"), "{rendered}");
        }
        other => panic!("expected `[](x >= 0)` refused, got {other:?}"),
    }
    // With Fair false the clause is `TRUE`, and the formula is the pair.
    let f = form_under(&spec, "SpecT", &[("Fair", false)]).expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
}

/// The modules of the guarded-fairness shapes below: a guard that is a
/// constant, one a definition stands for, and one the configuration may
/// replace (`RestartIsOwed`).
const OWED: &str = r#"
------------------------------ MODULE Owed ------------------------------------------------
VARIABLE x
CONSTANTS Returns, Crashes, Restarts
Init == x = 0
Next == x' = x + 1
RestartIsOwed == Returns
Mut_NotOwed == FALSE
Guarded == RestartIsOwed /\ Crashes => Restarts
Spec   == Init /\ [][Next]_x /\ (RestartIsOwed => WF_vars(Next))
SpecG  == Init /\ [][Next]_x /\ (Guarded => SF_vars(Next))
SpecC  == Init /\ [][Next]_x /\ (~RestartIsOwed => WF_vars(Next))
SpecP  == Init /\ [][Next]_x /\ (P(q) => WF_vars(Next))
P(q) == q
========================================================================================
"#;

#[test]
fn a_guard_that_a_definition_stands_for_is_folded_through_it() {
    // `RestartIsOwed => WF_vars(Restart)` with `RestartIsOwed == Returns`
    // (BuiltServices): the guard is the constant it stands for, read where
    // the definition was written, through as many definitions as it takes.
    let spec = single(OWED);
    let f = form_under(&spec, "Spec", &[("Returns", true)]).expect("owed");
    assert_eq!(named(&f), ("Init", "Next"));
    assert_eq!(f.fairness.len(), 1, "the guarded WF, kept");
    assert_eq!(f.settled.len(), 1);
    assert!(f.settled[0].holds);
    let f = form_under(&spec, "Spec", &[("Returns", false)]).expect("not owed");
    assert!(f.fairness.is_empty(), "`FALSE => F` is `TRUE`");
    assert!(!f.settled[0].holds);
    // Through two definitions and a conjunction of the constants.
    let f = form_under(
        &spec,
        "SpecG",
        &[("Returns", true), ("Crashes", true), ("Restarts", true)],
    )
    .expect("guarded");
    assert_eq!(f.fairness.len(), 1);
    assert_eq!(
        form_under(
            &spec,
            "SpecG",
            &[("Returns", true), ("Crashes", true), ("Restarts", false)]
        )
        .expect("guarded off")
        .fairness
        .len(),
        0
    );
    // A constant the configuration leaves open is still a refusal, through
    // the definition as directly: the guard names `Returns`, unset.
    assert!(matches!(
        form_under(&spec, "Spec", &[]),
        Err(BehaviorFormError::Unsupported(
            UnsupportedClause::Other { .. }
        ))
    ));
    // A negated one folds to its opposite.
    let f = form_under(&spec, "SpecC", &[("Returns", false)]).expect("owed, negated");
    assert_eq!(f.fairness.len(), 1);
    // A definition with a parameter stands for no value.
    assert!(matches!(
        form_under(&spec, "SpecP", &[]),
        Err(BehaviorFormError::Unsupported(
            UnsupportedClause::Other { .. }
        ))
    ));
}

/// A guard the configuration **replaces** is read as replaced: `CONSTANT
/// RestartIsOwed <- Mut_NoRestart` makes `BuiltServices`' guard `FALSE`, and
/// the fairness it guarded is none. Read as the module's own definition, the
/// guard held and the fairness was kept – assumed by a check that then
/// proved a property the mutant breaks.
#[test]
fn a_guard_the_configuration_replaces_is_read_as_replaced() {
    let spec = single(OWED);
    let module = spec.root_module().expect("a root module");
    let reports = check_spec(&spec);
    // `RestartIsOwed <- Mut_NotOwed`, `Mut_NotOwed == FALSE`.
    let replaced = |n: &str| {
        (n == "RestartIsOwed")
            .then(|| visible_definition(&spec, module, "Mut_NotOwed"))
            .flatten()
            .map(|d| (d.module, d.body))
    };
    let f = nixie_tla_syntax::safety_form_configured(
        &spec,
        module,
        &reports,
        "SpecC",
        &|_| Some(true),
        &replaced,
    )
    .expect("decomposes");
    // `SpecC == … /\ (~RestartIsOwed => WF_vars(Next))`: the guard is
    // `~FALSE`, so the fairness is kept.
    assert_eq!(f.fairness.len(), 1);
    assert!(f.settled[0].holds);
    // And the un-negated guard lets it go.
    let f = nixie_tla_syntax::safety_form_configured(
        &spec,
        module,
        &reports,
        "Spec",
        &|_| Some(true),
        &replaced,
    )
    .expect("decomposes");
    assert!(f.fairness.is_empty(), "`FALSE => WF` is `TRUE`");
    assert!(!f.settled[0].holds);
    // A replacement with parameters stands for no value: refused, as a
    // parameterised definition is.
    let parametrised = |n: &str| {
        (n == "RestartIsOwed")
            .then(|| visible_definition(&spec, module, "P"))
            .flatten()
            .map(|d| (d.module, d.body))
    };
    assert!(matches!(
        nixie_tla_syntax::safety_form_configured(
            &spec,
            module,
            &reports,
            "Spec",
            &|_| Some(true),
            &parametrised,
        ),
        Err(BehaviorFormError::Unsupported(
            UnsupportedClause::Other { .. }
        ))
    ));
}

/// A fairness definition the configuration **replaces** is read as replaced
/// too (mitos's mutants write `Fairness <- Mut_Fairness` to drop a conjunct):
/// `Fairness` abbreviating `WF_x(Next) /\ SF_x(Step)`, replaced by a
/// definition of `WF_x(Next)` alone, reports the one clause. Read as
/// parsed, the walk assumed both, and a property the mutant breaks was
/// proved.
#[test]
fn a_fairness_abbreviation_the_configuration_replaces_is_read_as_replaced() {
    let spec = single(
        r#"---- MODULE Replaced ----
VARIABLE x
Init == x = 0
Next == x' = x + 1 \/ (x' = x)
Step == x = 0 /\ x' = 1
Fairness == WF_x(Next) /\ SF_x(Step)
Mut_Fairness == WF_x(Next)
Spec == Init /\ [][Next]_x /\ Fairness
====
"#,
    );
    let module = spec.root_module().expect("a root module");
    let reports = check_spec(&spec);
    let replaced = |n: &str| {
        (n == "Fairness")
            .then(|| visible_definition(&spec, module, "Mut_Fairness"))
            .flatten()
            .map(|d| (d.module, d.body))
    };
    let f = nixie_tla_syntax::safety_form_configured(
        &spec,
        module,
        &reports,
        "Spec",
        &|_| None,
        &replaced,
    )
    .expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    assert_eq!(
        f.fairness
            .iter()
            .map(|c| c.rendered.as_str())
            .collect::<Vec<_>>(),
        ["WF_x(Next)"]
    );
    // As parsed: both clauses.
    let f = safety_form(&spec, module, &reports, "Spec").expect("decomposes");
    assert_eq!(f.fairness.len(), 2);
    // The name replaced reads as constant-level – its own body a member
    // reached through a named instance – and the replacement is a `WF`
    // node: classified by what the replacement visibly contains, not taken
    // for an initial predicate and lowered into the node.
    let s = Scratch::new(
        "replaced-behind-an-instance",
        &[
            (
                "Base.tla",
                "---- MODULE Base ----\nVARIABLE x\nStep == x' = x + 1\nFairness == \
                 WF_x(Step)\n====\n",
            ),
            (
                "M.tla",
                "---- MODULE M ----\nVARIABLE y\nK == INSTANCE Base WITH x <- y\nInit == y = 0\n\
                 Next == K!Step\nFairness == K!Fairness\nMut_Fairness == WF_y(Next)\n\
                 Spec == Init /\\ [][Next]_y /\\ Fairness\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("M.tla")).expect("loads");
    let module = spec.root_module().expect("a root module");
    let reports = check_spec(&spec);
    let replaced = |n: &str| {
        (n == "Fairness")
            .then(|| visible_definition(&spec, module, "Mut_Fairness"))
            .flatten()
            .map(|d| (d.module, d.body))
    };
    let f = nixie_tla_syntax::safety_form_configured(
        &spec,
        module,
        &reports,
        "Spec",
        &|_| None,
        &replaced,
    )
    .expect("decomposes");
    assert_eq!(named(&f), ("Init", "Next"));
    let rendered: Vec<&str> = f.fairness.iter().map(|c| c.rendered.as_str()).collect();
    assert_eq!(rendered, ["WF_y(Next)"]);
}

#[test]
fn fairness_behind_a_constant_written_as_a_disjunction_is_reported() {
    // `~Flaky \/ (WF … /\ SF …)` and `Flaky \/ WF …` are `Flaky => …` and
    // `~Flaky => …`: a fairness conjunct whose condition the lowering
    // decides per instance, from the constants – as `Fair => SF_x(Next)`
    // is. The configuration's constants need not fold it.
    let spec = single(
        r#"
------------------------------ MODULE Behind -------------------------------------------
VARIABLE x
CONSTANTS Flaky, Parts
Init == x = 0
Next == x' = x + 1
On(part) == part \in Parts
Spec   == Init /\ [][Next]_x /\ (~Flaky \/ (WF_x(Next) /\ SF_x(Next)))
Plain  == Init /\ [][Next]_x /\ (Flaky \/ WF_x(Next))
Part   == Init /\ [][Next]_x /\ (~On("a") \/ \A i \in {1, 2} : WF_x(Next))
Two    == Init /\ [][Next]_x /\ (WF_x(Next) \/ SF_x(Next))
State  == Init /\ [][Next]_x /\ (x > 0 \/ WF_x(Next))
========================================================================================
"#,
    );
    for (name, weak, quantified, rendered) in [
        ("Spec", false, false, "~Flaky"),
        ("Plain", true, false, "Flaky"),
        ("Part", true, false, "~On"),
    ] {
        let f = form(&spec, name).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(named(&f), ("Init", "Next"), "{name}");
        assert_eq!(f.fairness.len(), 1, "{name}");
        let c = &f.fairness[0];
        assert_eq!((c.weak, c.quantified), (weak, quantified), "{name}");
        assert!(c.rendered.contains(rendered), "{name}: {}", c.rendered);
    }
    // A disjunction of two fairness conditions is no instance's, and a
    // left side that reads the state is not a constant's: refused by name,
    // as they were.
    for name in ["Two", "State"] {
        match form(&spec, name) {
            Err(BehaviorFormError::Unsupported(UnsupportedClause::Other { rendered, .. })) => {
                assert!(rendered.contains("WF_x"), "{name}: {rendered}");
            }
            other => panic!("expected {name} refused, got {other:?}"),
        }
    }
}
