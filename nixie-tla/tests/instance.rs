//! `INSTANCE` substitution.
//!
//! `EXTENDS` makes another module's definitions visible unchanged; `INSTANCE`
//! makes them visible *after substituting* for that module's declared
//! constants and variables. The substitution is the whole difference, and it
//! is why an instance member cannot simply be inlined the way an extended one
//! can.

use nixie_tla::Lowerer;
use nixie_tla_syntax::Loader;
use std::path::PathBuf;

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "nixie-tla-inst-{tag}-{}-{:?}",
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
    fn path(&self, n: &str) -> PathBuf {
        self.0.join(n)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Lower `name` in the root module of the spec rooted at `file`.
fn lower_in(dir: &Scratch, file: &str, name: &str) -> String {
    let spec = Loader::new().load(&dir.path(file)).expect("spec loads");
    let root = spec.root_module().expect("root module").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    match low.lower_named(&root, name) {
        Ok(k) => format!("{k:?}"),
        Err(e) => panic!("lowering {name} failed: {e}"),
    }
}

#[test]
fn a_named_instance_substitutes_its_with_clause() {
    let s = Scratch::new(
        "named",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v\nCONSTANT c\nBoth == v = c\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE w\nI == INSTANCE Inner WITH v <- w, c <- 7\n\
                 A == I!Both\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    // The substitution must have happened: `w` and 7, never Inner's own
    // `v` and `c`.
    assert!(out.contains("\"w\""), "substituted variable missing: {out}");
    assert!(out.contains("\"7\""), "substituted constant missing: {out}");
    assert!(!out.contains("\"v\""), "Inner's own name leaked: {out}");
    assert!(!out.contains("\"c\""), "Inner's own name leaked: {out}");
}

/// A declared **operator** constant is substituted by an operator:
/// `CONSTANT P(_, _)` in the instantiated module, `WITH P <- Q` in the
/// instance, and every `P(a, b)` inside the module is `Q(a, b)`. Lowered as
/// a value, the replacement never applied and `P` stayed an opaque constant
/// the encoder declines (`ConstantOperatorImpl.tla`, a cell of Apalache's
/// suite). A `LAMBDA` is an operator too.
#[test]
fn an_operator_constant_is_substituted_by_an_operator() {
    let s = Scratch::new(
        "operator",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nCONSTANTS A, B, P(_, _)\nGood == \\E a \\in A, b \\in B: P(a, b)\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nEqual(x, y) == x = y\nI == INSTANCE Inner WITH A <- {0, 1}, B <- {1, 2}, P <- Equal\n\
                 L == INSTANCE Inner WITH A <- {0, 1}, B <- {2, 3}, P <- LAMBDA x, y: x + 1 = y\n\
                 A == I!Good\nB == L!Good\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    assert!(
        out.contains("Eq("),
        "the replacement operator's body is applied: {out}"
    );
    assert!(out.contains("\"1\""), "{out}");
    assert!(
        !out.contains("Opaque(\"P\""),
        "the operator constant stayed opaque: {out}"
    );
    assert!(!out.contains("Opaque(\"Equal\""), "{out}");
    let out = lower_in(&s, "Outer.tla", "B");
    assert!(
        out.contains("Arith(Add"),
        "the LAMBDA's body is applied: {out}"
    );
    assert!(!out.contains("Opaque(\"P\""), "{out}");
}

/// The replacement must take as many arguments as the declaration: a
/// mismatch is reported at the instance, by name.
#[test]
fn an_operator_replacement_of_the_wrong_arity_is_reported() {
    let s = Scratch::new(
        "operator-arity",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nCONSTANT P(_, _)\nGood == P(1, 2)\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nOne(x) == x = 1\nI == INSTANCE Inner WITH P <- One\nA == I!Good\n====\n",
            ),
        ],
    );
    let spec = Loader::new()
        .load(&s.path("Outer.tla"))
        .expect("spec loads");
    let root = spec.root_module().expect("root module");
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    let err = low.lower_named(root, "A").expect_err("the arity is wrong");
    assert!(
        err.to_string().contains("argument") && err.to_string().contains("P"),
        "{err}"
    );
}

/// An `INSTANCE` of a **built-in** module – `INSTANCE Apalache`
/// (`TestSequencesExt.tla`), `LOCAL INSTANCE Bags` inside the community
/// `BagsExt` – has no text to look through and needs none: its members are
/// the built-in operators, and `A!SetToBag({1})` lowers as `SetToBag({1})`
/// does. It was "neither defined in this file nor loaded from the search
/// path". A `WITH` clause on one substitutes for nothing the module
/// declares, and is reported.
#[test]
fn an_instance_of_a_built_in_module_resolves_its_members_by_name() {
    let s = Scratch::new(
        "builtin",
        &[(
            "Outer.tla",
            "---- MODULE Outer ----\nEXTENDS Integers, Bags\nA == INSTANCE Bags\n\
             B == A!SetToBag({1})\nC == SetToBag({1})\nD == A!EmptyBag\n====\n",
        )],
    );
    let through = lower_in(&s, "Outer.tla", "B");
    let direct = lower_in(&s, "Outer.tla", "C");
    assert_eq!(through, direct, "the member lowers as the bare name does");
    assert!(!through.contains("Opaque(\"SetToBag\""), "{through}");
    // A nullary member, the same way.
    let s = Scratch::new(
        "builtin-nullary",
        &[(
            "Outer.tla",
            "---- MODULE Outer ----\nEXTENDS Integers, Bags\nA == INSTANCE Bags\n\
             B == A!EmptyBag\nC == EmptyBag\n====\n",
        )],
    );
    assert_eq!(
        lower_in(&s, "Outer.tla", "B"),
        lower_in(&s, "Outer.tla", "C")
    );
    let spec = Loader::new()
        .load(&s.path("Outer.tla"))
        .expect("spec loads");
    let root = spec.root_module().expect("root module").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    low.lower_named(&root, "B").expect("lowers");
    assert!(
        low.missing_instances().is_empty(),
        "a built-in target is not missing"
    );
    assert!(low.instance_problems().is_empty());

    let s = Scratch::new(
        "builtin-with",
        &[(
            "Outer.tla",
            "---- MODULE Outer ----\nEXTENDS Integers, Bags\nA == INSTANCE Bags WITH x <- 1\n\
             B == TRUE\n====\n",
        )],
    );
    let spec = Loader::new()
        .load(&s.path("Outer.tla"))
        .expect("spec loads");
    let root = spec.root_module().expect("root module").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    low.lower_named(&root, "B").expect("lowers");
    let problems = low.instance_problems();
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert_eq!(problems[0].0, "Bags");
    assert!(problems[0].2.contains("built-in"), "{problems:?}");
}

#[test]
fn an_unsubstituted_declaration_takes_the_same_name_here() {
    // TLA+ substitutes a declared name with no `WITH` clause by the same-named
    // symbol of the instantiating module.
    let s = Scratch::new(
        "implicit",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v\nGet == v\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE v\nI == INSTANCE Inner\nA == I!Get\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    assert!(out.contains("\"v\""), "{out}");
}

#[test]
fn a_member_with_arguments_through_a_substituting_instance_binds_each_to_its_own() {
    // The member's arguments bind its parameters, and the substitutions the
    // instantiated module's declared names, each to its own. The two came
    // off the lowering machine's value stack in the wrong order: `I!F(1)`
    // through `WITH c <- 5` bound `F`'s parameter to `5` and read `c` as
    // `1`, and every implicit substitution shifted by as many places as the
    // member took arguments: `Hosted`'s `I!Live(0)` read the kernel's record
    // `k` as the integer pinned for `Faults`. Here one substitution and one
    // argument (`C`: `1 - 5`, not `5 - 1`), an explicit and an implicit one
    // beside one argument (`A`: `4 * 5 + 1`), and two of each (`B`).
    let s = Scratch::new(
        "args-shift",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v, w\nCONSTANT c\n\
                 F(t) == v * c + t\nG(t, u) == (v * c + t) * 10 + (w * 2 + u)\n\
                 H(t) == t - c\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE v, w\nCONSTANT c\n\
                 I == INSTANCE Inner WITH c <- 5\n\
                 A == I!F(1)\nB == I!G(1, 2)\nC == I!H(1)\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    let root = spec.root_module().expect("root module");
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    let mut env = nixie_tla::Env::default();
    env.insert("v".into(), nixie_tla::Value::Int(4));
    env.insert("w".into(), nixie_tla::Value::Int(3));
    let vars = std::sync::Arc::new(
        ["v", "w"]
            .into_iter()
            .map(nixie_tla::Name::from)
            .collect::<nixie_tla::Set<_>>(),
    );
    for (name, want) in [("A", 21), ("B", 218), ("C", -4)] {
        let k = low
            .lower_named(root, name)
            .unwrap_or_else(|e| panic!("{name} lowers: {e}"));
        let got = nixie_tla::Evaluator::new()
            .eval_in(&k, &mut env, None, &vars)
            .unwrap_or_else(|e| panic!("{name} evaluates: {e}"));
        assert_eq!(got, nixie_tla::Value::Int(want), "{name}: {k:?}");
    }
}

#[test]
fn instance_members_may_take_arguments() {
    let s = Scratch::new(
        "args",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT c\nAdd(a) == a + c\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nEXTENDS Integers\nI == INSTANCE Inner WITH c <- 5\n\
                 A == I!Add(3)\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    assert!(out.contains("\"3\"") && out.contains("\"5\""), "{out}");
}

#[test]
fn a_member_reaching_another_member_stays_inside_the_instance() {
    // `Outer` also defines `Helper`. The one `Inner!Uses` sees must be
    // `Inner`'s, under `Inner`'s substitution -- not the instantiating
    // module's same-named definition.
    let s = Scratch::new(
        "shadow",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v\nHelper == v\nUses == Helper\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE w\nHelper == 999\n\
                 I == INSTANCE Inner WITH v <- w\nA == I!Uses\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    assert!(out.contains("\"w\""), "{out}");
    assert!(
        !out.contains("999"),
        "the instantiating module's `Helper` must not be used: {out}"
    );
}

#[test]
fn an_unnamed_instance_makes_members_visible_unprefixed() {
    let s = Scratch::new(
        "open",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v\nGet == v\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE w\nINSTANCE Inner WITH v <- w\nA == Get\n====\n",
            ),
        ],
    );
    let out = lower_in(&s, "Outer.tla", "A");
    assert!(out.contains("\"w\""), "{out}");
}

#[test]
fn the_loader_follows_instance_targets() {
    // `INSTANCE` targets are not `EXTENDS` dependencies, but they still have
    // to be loaded or the member cannot be resolved at all.
    let s = Scratch::new(
        "load",
        &[
            ("Inner.tla", "---- MODULE Inner ----\nK == 1\n====\n"),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nI == INSTANCE Inner\nA == I!K\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    assert!(
        spec.modules.iter().any(|(n, _)| n == "Inner"),
        "the instantiated module must be loaded: {:?}",
        spec.modules.iter().map(|(n, _)| n).collect::<Vec<_>>()
    );
    // …but it must not become an import: `INSTANCE` substitutes, it does not
    // make names visible.
    let Some(root) = spec.root_module() else {
        panic!("no root");
    };
    assert!(root.extends().is_empty());
}

#[test]
fn an_unknown_instance_is_reported_by_name() {
    let s = Scratch::new(
        "unknown",
        &[(
            "Outer.tla",
            "---- MODULE Outer ----\nA == Missing!Op\n====\n",
        )],
    );
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    let root = spec.root_module().expect("root").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    let e = low.lower_named(&root, "A").map(|_| ()).unwrap_err();
    assert!(
        format!("{e}").contains("Missing!Op"),
        "the diagnostic must name it: {e}"
    );
}

#[test]
fn an_instance_inside_a_let_resolves_and_substitutes() {
    let s = Scratch::new(
        "letinst",
        &[
            (
                "A.tla",
                "---- MODULE A ----\nVARIABLE v\nCONSTANT c\nF == v + c\n====\n",
            ),
            (
                "B.tla",
                "---- MODULE B ----\nVARIABLES w, q\n\
                 N == LET M == INSTANCE A WITH v <- w, c <- 41 IN M!F\n\
                 ==== \n",
            ),
        ],
    );
    let out = lower_in(&s, "B.tla", "N");
    // Under the LET-level substitution: `w + 41`, never A's own `v` or `c`.
    assert!(out.contains("w"), "substituted variable: {out}");
    assert!(out.contains("41"), "substituted constant: {out}");
}

/// The LET-scoped instance must vanish after the LET: a same-named
/// module-level instance is what `M!F` means outside the body.
#[test]
fn a_let_instance_is_scoped_and_restores_the_outer_one() {
    let s = Scratch::new(
        "letshadow",
        &[
            ("A.tla", "---- MODULE A ----\nCONSTANT c\nF == c\n====\n"),
            (
                "B.tla",
                "---- MODULE B ----\n\
                 I == INSTANCE A WITH c <- 1\n\
                 In == LET I == INSTANCE A WITH c <- 2 IN I!F\n\
                 Out == I!F\n\
                 ====\n",
            ),
        ],
    );
    let inner = lower_in(&s, "B.tla", "In");
    assert!(inner.contains('2'), "the LET instance wins inside: {inner}");
    assert!(!inner.contains('1'), "not the outer one inside: {inner}");
    let outer = lower_in(&s, "B.tla", "Out");
    assert!(
        outer.contains('1'),
        "the module-level one after the LET: {outer}"
    );
}

/// A LET-level instance whose target was never loaded is a hard error at
/// the instance itself, not a name error at the use.
#[test]
fn a_let_instance_with_a_missing_target_errors_at_the_instance() {
    let s = Scratch::new(
        "letmissing",
        &[(
            "B.tla",
            "---- MODULE B ----\nN == LET M == INSTANCE Nowhere IN M!F\n====\n",
        )],
    );
    let spec = Loader::new().load(&s.path("B.tla")).expect("loads");
    let root = spec.root_module().expect("root").clone();
    let mut low = Lowerer::new();
    low.add_spec(&spec);
    let e = low.lower_named(&root, "N").map(|_| ()).unwrap_err();
    assert!(
        format!("{e}").contains("Nowhere"),
        "the diagnostic names the missing module: {e}"
    );
}

/// test59.tla's exact shape: the LET also mixes an ordinary definition
/// with the instance, and the member is used under a prime-relevant
/// expression.
#[test]
fn a_let_instance_with_a_sibling_definition_test59_shape() {
    let s = Scratch::new(
        "test59",
        &[
            (
                "test59a.tla",
                "---- MODULE test59a ----\nEXTENDS Naturals\nVARIABLE x\nxplus1 == x+1\n====\n",
            ),
            (
                "test59.tla",
                "---- MODULE test59 ----\nEXTENDS Naturals\nVARIABLE y\n\
                 Next == LET x == y+1\n\
                 \t\t  M == INSTANCE test59a\n\
                 \t\tIN  y' = (M!xplus1 - 1) % 5\n\
                 ====\n",
            ),
        ],
    );
    let out = lower_in(&s, "test59.tla", "Next");
    // The LET's `x == y+1` is test59a's `VARIABLE x` implicit substitution,
    // so `M!xplus1` is `(y+1) + 1` – never test59a's own free `x`.
    assert!(
        out.contains("Prime(Var(Name(\"y\")))"),
        "the next-state relation: {out}"
    );
    assert!(
        !out.contains("Var(Name(\"x\"))"),
        "test59a's variable never appears free: {out}"
    );
    assert!(
        out.contains("Arith(Add, Arith(Add, Var(Name(\"y\")), Int(\"1\")), Int(\"1\"))"),
        "M!xplus1 is (y+1)+1: {out}"
    );
}

/// The temporal structure of a lowered property, drawn as a line: `[]`,
/// `<>`, the connectives, and each state leaf as the free names it reads.
fn shape(t: &nixie_tla::Temporal, out: &mut String) {
    use nixie_tla::Temporal as T;
    match t {
        T::Node(k) => {
            let mut names: Vec<String> = Vec::new();
            let mut stack = vec![k];
            let mut seen = std::collections::HashSet::new();
            while let Some(x) = stack.pop() {
                if !seen.insert(std::sync::Arc::as_ptr(x)) {
                    continue;
                }
                if let nixie_tla::Kera::Var(n) = x.as_ref()
                    && !names.iter().any(|m| m == n.as_str())
                {
                    names.push(n.as_str().to_string());
                }
                stack.extend(x.as_ref().children());
            }
            names.sort();
            out.push_str(&format!("({})", names.join(",")));
        }
        T::Always(x) => {
            out.push_str("[]");
            shape(x, out);
        }
        T::Eventually(x) => {
            out.push_str("<>");
            shape(x, out);
        }
        T::Not(x) => {
            out.push('~');
            shape(x, out);
        }
        T::And(a, b) => connective("/\\", a, b, out),
        T::Or(a, b) => connective("\\/", a, b, out),
        T::Implies(a, b) => connective("=>", a, b, out),
        T::Equiv(a, b) => connective("<=>", a, b, out),
        T::Ite(c, a, b) => {
            out.push('(');
            shape(c, out);
            out.push_str(" ? ");
            shape(a, out);
            out.push_str(" : ");
            shape(b, out);
            out.push(')');
        }
    }
}

fn connective(op: &str, a: &nixie_tla::Temporal, b: &nixie_tla::Temporal, out: &mut String) {
    out.push('(');
    shape(a, out);
    out.push_str(&format!(" {op} "));
    shape(b, out);
    out.push(')');
}

/// The modules of the instance shapes below: `Inner` declares a variable
/// and a constant, and its temporal property names both.
const TEMPORAL_MODULES: &[(&str, &str)] = &[
    (
        "Inner.tla",
        "---- MODULE Inner ----\nVARIABLE x\nCONSTANT N\nInit == x = 0\n\
         Next == x' = IF x = N THEN 0 ELSE x + 1\n\
         Runs == [](x < N => <>(x = N))\nSafe == Init /\\ [][Next]_x\n\
         ViaRuns == Runs /\\ []TRUE\n====\n",
    ),
    (
        "Outer.tla",
        "---- MODULE Outer ----\nVARIABLE y\nCONSTANT M\n\
         I == INSTANCE Inner WITH x <- y, N <- M\n\
         Runs == I!Runs\nHub == /\\ I!Runs /\\ I!ViaRuns /\\ []TRUE\n\
         Refines == I!Safe\n====\n",
    ),
];

/// Lower `name` of `Outer` to its temporal structure, with the spec's level
/// reports given (`given`) or without them.
fn temporal_of(name: &str, given: bool) -> nixie_tla::Temporal {
    let s = Scratch::new("temporal-member", TEMPORAL_MODULES);
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    let root = spec.root_module().expect("root module");
    let reports = nixie_tla_syntax::check_spec(&spec);
    let mut low = Lowerer::new();
    if given {
        low = low.with_levels(&reports);
    }
    low.add_spec(&spec);
    let home = reports
        .iter()
        .find(|(n, _)| n == "Outer")
        .map(|(_, r)| r)
        .expect("Outer's report");
    let body = root
        .units
        .iter()
        .find_map(|u| match &u.kind {
            nixie_tla_syntax::UnitKind::OpDef { name: n, body, .. } if n.name == name => Some(body),
            _ => None,
        })
        .expect("defined");
    low.lower_temporal(root, body, home)
        .unwrap_or_else(|e| panic!("`{name}` lowers: {e}"))
}

/// A temporal-level member of a named instance is walked **through** the
/// instance: `Runs == I!Runs` is `[]`/`<>` over `Inner`'s body under the
/// substitution, read in `Inner`'s own names. The level report of the
/// instantiating module cannot resolve `I!Runs` and reads `Runs` as
/// constant-level, so the ordinary lowering met `Inner`'s `<>` and refused
/// it ("the temporal operator `<>` has no kernel form": `Hosted`'s seven
/// configurations); a conjunction of such members, as `Product`'s
/// `HubSteps`, met the `[A]_v`. Inside the body, a bare name that is
/// temporal-level there is the instantiated module's own definition: the
/// walk's module's same-named one, if any, is not looked at.
#[test]
fn a_temporal_member_of_a_named_instance_is_walked_through_the_instance() {
    for given in [true, false] {
        let mut out = String::new();
        shape(&temporal_of("Runs", given), &mut out);
        assert_eq!(
            out, "[]((M,y) => <>(M,y))",
            "reports given: {given}: `[](y < M => <>(y = M))`, never `Inner`'s `x` and `N`"
        );
        let mut out = String::new();
        shape(&temporal_of("Hub", given), &mut out);
        assert_eq!(
            out, "(([]((M,y) => <>(M,y)) /\\ ([]((M,y) => <>(M,y)) /\\ []())) /\\ []())",
            "reports given: {given}: three conjuncts, the member's own conjunction flattened into the tableau's"
        );
    }
}

/// A member through the instance that is an action-level property is a
/// leaf the tableau reads on each step, under the substitution: `I!Safe`
/// is `Inner`'s `Init` and its `[][Next]_x` with `x` as `y`.
#[test]
fn a_members_action_property_through_an_instance_is_its_step_under_the_substitution() {
    let mut out = String::new();
    shape(&temporal_of("Refines", true), &mut out);
    // The step is `Next \\/ y' = y`, one leaf: its free names are `M` and
    // `y`, the prime read on the step.
    assert_eq!(
        out, "((y) /\\ [](M,y))",
        "Init /\\ [][Next]_y, `Next \\/ y' = y`"
    );
}

/// A call of **another module's** operator of the same name, through an
/// instance, is not a recursion: `Step(l) == x = 0 /\ P!Step(l)` calls
/// `Inner`'s `Step` under the substitution. Counted as the definition's own,
/// it marked `Step` recursive, and under `with_recursive_calls` the call
/// was kept as a `RecCall` whose action-level body the explicit engine read
/// as a guard (`Hosted`'s `HoldReq(l) == Drives(l) /\ ExOnly(P!HoldReq(l))`
/// read `flight'` before the action assigned it). The definition is inlined,
/// its body a step; a definition that names itself bare is recursive still.
#[test]
fn a_call_of_another_modules_operator_of_the_same_name_is_not_a_recursion() {
    let s = Scratch::new(
        "not-recursive",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE x\nCONSTANT N\n\
                 Step(l) == x' = l /\\ x >= 0\n\
                 Again(l) == x' = l /\\ x >= 0 /\\ (l = 0 \\/ Again(l - 1))\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE x\nCONSTANT N\n\
                 P == INSTANCE Inner WITH x <- x, N <- N\n\
                 Step(l) == x = 0 /\\ P!Step(l)\n\
                 Next == \\E l \\in {1} : Step(l)\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    let root = spec.root_module().expect("root module");
    let mut low = Lowerer::new().with_recursive_calls();
    low.add_spec(&spec);
    let next = low.lower_named(root, "Next").expect("lowers");
    let mut calls: Vec<String> = Vec::new();
    let mut stack = vec![&next];
    let mut seen = std::collections::HashSet::new();
    while let Some(x) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(x)) {
            continue;
        }
        if let nixie_tla::Kera::RecCall { name, .. } = x.as_ref()
            && !calls.iter().any(|c| c == name.as_str())
        {
            calls.push(name.as_str().to_string());
        }
        stack.extend(x.as_ref().children());
    }
    assert!(
        calls.is_empty(),
        "`Step` is inlined, not called: the only call the lowering could keep is {calls:?}"
    );
    let defs = low.recursive_definitions().expect("defs");
    assert!(
        !defs.contains_key("Step"),
        "`Step` is no recursive definition: {:?}",
        defs.keys().collect::<Vec<_>>()
    );
}

/// A member applied again under one substitution is taken as that application
/// came to, and a member read under another substitution is another: the
/// instance contexts of one content are one, so `I!F(1)` a third time is the
/// first's lowering, and `J!F(1)` – `c <- 7` and `v <- w * 2` – never `I`'s.
#[test]
fn a_member_applied_again_under_one_substitution_is_that_application() {
    let s = Scratch::new(
        "applied-again",
        &[
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE v, w\nCONSTANT c\n\
                 F(t) == v * c + t + w\nG(t) == F(t) * 10 + F(t)\n====\n",
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nVARIABLE v, w\nCONSTANT c\n\
                 I == INSTANCE Inner WITH c <- 5\n\
                 J == INSTANCE Inner WITH c <- 7, v <- w * 2\n\
                 K == <<I!F(1), J!F(1), I!F(1), J!F(1), I!F(2), J!F(1), I!F(1), J!G(1), I!G(1)>>\n====\n",
            ),
        ],
    );
    let spec = Loader::new().load(&s.path("Outer.tla")).expect("loads");
    let root = spec.root_module().expect("root module");
    let mut low = Lowerer::new().with_shared_terms();
    low.add_spec(&spec);
    let mut env = nixie_tla::Env::default();
    env.insert("v".into(), nixie_tla::Value::Int(4));
    env.insert("w".into(), nixie_tla::Value::Int(3));
    let vars = std::sync::Arc::new(
        ["v", "w"]
            .into_iter()
            .map(nixie_tla::Name::from)
            .collect::<nixie_tla::Set<_>>(),
    );
    let k = low
        .lower_named(root, "K")
        .unwrap_or_else(|e| panic!("K lowers: {e}"));
    let got = nixie_tla::Evaluator::new()
        .eval_in(&k, &mut env, None, &vars)
        .unwrap_or_else(|e| panic!("K evaluates: {e}"));
    // I!F(t) = 4 * 5 + t + 3; J!F(t) = 6 * 7 + t + 3; G(t) = F(t) * 10 + F(t).
    let want = vec![24, 46, 24, 46, 25, 46, 24, 506, 264];
    let nixie_tla::Value::Tuple(xs) = got else {
        panic!("a tuple")
    };
    let got: Vec<i128> = xs
        .iter()
        .map(|x| match x {
            nixie_tla::Value::Int(i) => *i,
            _ => panic!("an integer"),
        })
        .collect();
    assert_eq!(got, want);
}
