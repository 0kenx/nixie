//! A behaviour formula, a role, an invariant or a property that is a member
//! of an **unnamed** `INSTANCE`, or is reached through one: read under the
//! instance's substitution, wherever the instance is written. Every verdict
//! here is TLC 2.19's on the same files.
//!
//! The definition was found and the instance forgotten: `INSTANCE Base WITH
//! N <- 3` beside a constant `N = 1` checked `Base` at 1, and an invariant
//! that fails was proved; in a module reached by `EXTENDS` the name was
//! refused.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, ConfigValue, LoadedSpec, RoleSource};

const BASE: &str = r"---- MODULE Base ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Up == x < N /\ x' = x + 1
Next == Up \/ (x = N /\ x' = 0)
Spec == Init /\ [][Next]_x
Fair == Spec /\ WF_x(Next)
Small == x <= N
Low == x < 2
Top == []<>(x = N)
====";

const MID: &str = r"---- MODULE Mid ----
EXTENDS Naturals
VARIABLE y
Lim == 3
INSTANCE Base WITH x <- y, N <- Lim
MSpec == Init /\ [][Next]_y
MFair == MSpec /\ WF_y(Next)
====";

const ROOT: &str = r"---- MODULE Root ----
EXTENDS Mid
RSpec == Init /\ [][Next]_y
====";

/// `Mid` read through a name, beside definitions of the same names.
const SHADOW: &str = r"---- MODULE Shadow ----
EXTENDS Naturals
VARIABLE y
Lim == 2
M == INSTANCE Mid
Init == y = 1
SSpec == M!MSpec
Low == y < 3
====";

/// The verdict in a word, and the states found.
fn check(modules: &[(&str, &str)], cfg: &str) -> (String, usize) {
    let spec = LoadedSpec {
        modules: modules
            .iter()
            .map(|(name, src)| {
                let file = nixie_tla_syntax::parse_file(src).expect("parses");
                ((*name).to_string(), file.module)
            })
            .collect(),
        root: modules.last().expect("a root").0.to_string(),
        missing: Vec::new(),
        cycles: Vec::new(),
        annotations: Vec::new(),
        type_aliases: Vec::new(),
    };
    let (_, module) = spec.modules.last().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let constant = |n: &str| match config.assignments.get(n) {
        Some(ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = match &config.behavior {
        BehaviorSpec::Temporal(name) => Some(
            nixie_tla_syntax::safety_form_under(
                &spec,
                module,
                &nixie_tla_syntax::check_spec(&spec),
                name,
                &constant,
            )
            .expect("decomposes"),
        ),
        _ => None,
    };
    let named = |name: &str| RoleSource::Name {
        name: name.to_string(),
        home: module,
        through: Vec::new(),
    };
    let roles = SpecRoles {
        init: form
            .as_ref()
            .map_or_else(|| vec![named("Init")], |f| f.init.clone()),
        next: form
            .as_ref()
            .map_or_else(|| named("Next"), |f| f.next.clone()),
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
        form.as_ref().map_or(&[][..], |f| &f.fairness),
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    let mut stats = Stats::default();
    let said = match explicit::check(&prepared, &Options::default(), &mut stats) {
        Verdict::NoError { .. } => "no error".to_string(),
        Verdict::Invariant { name, .. } | Verdict::Property { name, .. } => {
            format!("{name} is violated")
        }
        Verdict::Unknown(why) => format!("unknown: {why}"),
        _ => "another verdict".to_string(),
    };
    (said, stats.states)
}

#[test]
fn a_spec_and_its_claims_are_read_through_an_unnamed_instance() {
    let mid = [("Base", BASE), ("Mid", MID)];
    let root = [("Base", BASE), ("Mid", MID), ("Root", ROOT)];
    for modules in [&mid[..], &root[..]] {
        let from = modules.last().expect("a root").0;
        for spec in ["Spec", "Fair", "MSpec", "MFair"] {
            let run = |claim: &str| check(modules, &format!("SPECIFICATION {spec}\n{claim}\n"));
            let of = format!("{from}: {spec}");
            assert_eq!(run("INVARIANT Small"), ("no error".into(), 4), "{of}");
            assert_eq!(
                run("INVARIANT Low"),
                ("Low is violated".into(), 3),
                "{of}"
            );
            let top = if spec.ends_with("Fair") {
                "no error"
            } else {
                "Top is violated"
            };
            assert_eq!(run("PROPERTY Top"), (top.into(), 4), "{of}");
        }
        assert_eq!(
            check(modules, "INIT Init\nNEXT Next\nINVARIANT Low\n"),
            ("Low is violated".into(), 3),
            "{from}"
        );
    }
    assert_eq!(
        check(&root, "SPECIFICATION RSpec\nINVARIANT Small\n"),
        ("no error".into(), 4)
    );
}

/// `M!MSpec`, whose `Init` and `Next` are `Mid`'s by its unnamed instance:
/// `Lim` and `Init` are `Mid`'s own, whatever the root has by those names.
#[test]
fn an_unnamed_instance_inside_a_named_one_is_read_through_both() {
    let modules = [("Base", BASE), ("Mid", MID), ("Shadow", SHADOW)];
    assert_eq!(
        check(&modules, "SPECIFICATION SSpec\nINVARIANT Low\n"),
        ("Low is violated".into(), 4)
    );
}

/// The `WITH`, not the root's definition or constant of the same name.
#[test]
fn a_spec_keeps_the_substitution_of_the_instance_it_comes_by() {
    let by_definition = r"---- MODULE Wrong ----
EXTENDS Naturals
VARIABLE x
N == 1
INSTANCE Base WITH N <- 3
Le1 == x <= 1
====";
    let by_constant = r"---- MODULE Wrong ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
INSTANCE Base WITH N <- N + 2
Le1 == x <= 1
====";
    for (src, cfg) in [(by_definition, ""), (by_constant, "CONSTANT N = 1\n")] {
        assert_eq!(
            check(
                &[("Base", BASE), ("Wrong", src)],
                &format!("{cfg}SPECIFICATION Spec\nINVARIANT Le1\n")
            ),
            ("Le1 is violated".into(), 3)
        );
    }
}

/// A guard of the fairness is settled by what the instance puts in the
/// constant's place, named or not: read by the root's constant of the same
/// name, `F <- ~F` assumed the fairness the specification leaves out, and
/// `Reach` was proved.
#[test]
fn a_fairness_guard_is_settled_under_the_instance_s_substitution() {
    let guard = r"---- MODULE Guard ----
EXTENDS Naturals
CONSTANT F
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ (F => WF_x(Next))
====";
    let named = r"---- MODULE Root ----
CONSTANT F
VARIABLE x
G == INSTANCE Guard WITH F <- ~F
RSpec == G!Spec
Reach == <>(x = 2)
====";
    let unnamed = r"---- MODULE Root ----
CONSTANT F
VARIABLE x
INSTANCE Guard WITH F <- ~F
RSpec == Spec
Reach == <>(x = 2)
====";
    for src in [named, unnamed] {
        for (f, said) in [("TRUE", "Reach is violated"), ("FALSE", "no error")] {
            assert_eq!(
                check(
                    &[("Guard", guard), ("Root", src)],
                    &format!("CONSTANT F = {f}\nSPECIFICATION RSpec\nPROPERTY Reach\n")
                ),
                (said.to_string(), 3),
                "F = {f}: {src}"
            );
        }
    }
}

/// `Spec == I!Init /\ [][I!Next]_v`, the pair written out: in the module of
/// the instance and in one that extends it, and where the instanced module
/// has the member by its own unnamed instance (`J`).
#[test]
fn the_pair_may_be_written_as_members_of_a_named_instance() {
    let direct = r"---- MODULE Dir ----
EXTENDS Naturals
VARIABLE y
Lim == 3
I == INSTANCE Base WITH x <- y, N <- Lim
J == INSTANCE Mid
DSpec == I!Init /\ [][I!Next]_y
DFair == I!Init /\ y < 1 /\ [][I!Next]_y /\ WF_y(I!Next)
DMid == J!Init /\ [][J!Next]_y
DInh == J!Spec
Low == y < 2
Small == y <= 3
Top == []<>(y = 3)
====";
    let above = r"---- MODULE DirX ----
EXTENDS Dir
XSpec == I!Init /\ [][I!Next]_y
XWhole == I!Spec
====";
    let modules = [
        ("Base", BASE),
        ("Mid", MID),
        ("Dir", direct),
        ("DirX", above),
    ];
    let cells: [(&[(&str, &str)], &[&str]); 2] = [
        (&modules[..3], &["DSpec", "DFair", "DMid", "DInh"]),
        (&modules, &["DSpec", "XSpec", "XWhole"]),
    ];
    for (modules, specs) in cells {
        for spec in specs {
            let run = |claim: &str| check(modules, &format!("SPECIFICATION {spec}\n{claim}\n"));
            assert_eq!(run("INVARIANT Small"), ("no error".into(), 4), "{spec}");
            assert_eq!(
                run("INVARIANT Low"),
                ("Low is violated".into(), 3),
                "{spec}"
            );
            let top = if *spec == "DFair" {
                "no error"
            } else {
                "Top is violated"
            };
            assert_eq!(run("PROPERTY Top"), (top.into(), 4), "{spec}");
        }
    }
}
