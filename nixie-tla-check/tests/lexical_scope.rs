//! Lexical scope in the lowerer (issue #20, `OptionTests.tla`).
//!
//! An operator body is lowered at each use, and its free names are the ones
//! in force **where it was written** – a `LET` definition's or a `LAMBDA`'s –
//! not the caller's. TLA+ has no dynamic scoping; the lowerer once did:
//! `OptionFunApp(__f, __o) == LET __app(__x) == __f[__x] IN OptionMap(__app,
//! __o)` resolved its own `__f` (a function) to `OptionMap`'s parameter
//! `__f(_)` at the use, and a `LAMBDA`'s free variable to the callee's
//! parameter of the same name – silently, where the names did not clash by
//! arity.

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, Roles, SetupError};

fn outcome(defs: &str, body: &str) -> Result<Outcome, SetupError> {
    // The claim is the invariant, over an unconstrained initial state: it
    // holds or is violated, which is what tells the two readings apart.
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers, Apalache, Option\n{defs}\nInit == TRUE\nNext == TRUE\nInv == {body}\n====\n"
    );
    // Loaded as the binary loads it, carried library included: `Option` is
    // one of the carried modules.
    // One directory per call: the tests run in parallel in one process, and a
    // directory named by the process alone was removed under a sibling.
    static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("nixie-lexical-{}-{call}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("M.tla");
    std::fs::write(&path, &src).expect("writes the specification");
    let spec = nixie_tla_syntax::Loader::new()
        .with_library(nixie_tla_check::library::apalache())
        .load(&path)
        .expect("loads");
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_with_config(
        &spec,
        module,
        Roles {
            init: "Init",
            next: "Next",
            inv: &["Inv"],
            constraints: &[],
        },
        &nixie_tla_syntax::TlcConfig::default(),
        &mut tm,
    )?;
    bmc.check(0, &mut tm)
}

/// A `LAMBDA`'s free variable is the caller's, not the callee's parameter of
/// the same name.
#[test]
fn a_lambdas_free_names_are_its_own() {
    let defs = r#"
\* @type: (Int => Int, Int) => Int;
F(g(_), y) == g(y) + y
"#;
    // `g(2) + 2` with `g(w) = w + y`, `y = 1`: 5. Read dynamically, the
    // lambda's `y` would be `F`'s own parameter (2) and the sum 6.
    assert_eq!(
        outcome(defs, r"LET y == 1 IN F(LAMBDA w: w + y, 2) = 5"),
        Ok(Outcome::NoViolationWithin(0))
    );
    assert_eq!(
        outcome(defs, r"LET y == 1 IN F(LAMBDA w: w + y, 2) = 6"),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// A `LET`-defined operator's free names are those of its `LET`, not of the
/// use site's inner scopes.
#[test]
fn a_let_operators_free_names_are_its_own() {
    let defs = r#"
\* @type: (Int => Int, Int) => Int;
F(g(_), y) == g(y) + y
"#;
    assert_eq!(
        outcome(defs, r"LET y == 1 IN LET h(w) == w + y IN F(h, 2) = 5"),
        Ok(Outcome::NoViolationWithin(0))
    );
    // An inner `y` between the definition and the use does not reach `h`'s
    // `y`: TLA+ binds at the definition.
    assert_eq!(
        outcome(
            defs,
            r"LET y == 1 IN LET h(w) == w + y IN LET y == 100 IN F(h, 2) = 5"
        ),
        Ok(Outcome::NoViolationWithin(0))
    );
}

/// The shape that found it: `Option.tla`'s `OptionFunApp(__f, __o)`, whose
/// `LET __app(__x) == __f[__x]` names the *function* `__f` while
/// `OptionMap(__f(_), __o)`'s body – where `__app` is applied – has an
/// operator parameter of the same name.
#[test]
fn option_fun_app_reads_its_own_f() {
    let body = r#"
LET f == [x \in 1..3 |-> x + 1] IN
/\ OptionFunApp(f, Some(1)) = Some(2)
/\ OptionFunApp(f, None) = None
"#;
    assert_eq!(outcome("", body), Ok(Outcome::NoViolationWithin(0)));
    assert_eq!(
        outcome(
            "",
            r"LET f == [x \in 1..3 |-> x + 1] IN OptionFunApp(f, Some(1)) = Some(3)"
        ),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// A nullary definition with a polymorphic body is not shared between its
/// uses: `Empty == {}` is `Set(Int)` in one conjunct and `Set(Str)` in the
/// next. Shared, it was typed once and the second use was a type error –
/// `Option.tla`'s `None` refused every `OptionMap` used at two types.
#[test]
fn a_polymorphic_definition_is_typed_per_use() {
    let defs = "Empty == {}\nEmptySeq == <<>>\nNone2 == None";
    assert_eq!(
        outcome(
            defs,
            r#"/\ Empty \subseteq {1}
              /\ Empty \subseteq {"a"}
              /\ EmptySeq = SubSeq(<<1, 2>>, 2, 1)
              /\ None2 = None"#
        ),
        Ok(Outcome::NoViolationWithin(0))
    );
    // A definition that names its elements is monomorphic, as it should be.
    let err = outcome(
        "Full == {1, 2}",
        r#"/\ Full \subseteq {1} /\ Full \subseteq {"a"}"#,
    )
    .expect_err("a set of integers is not a set of strings");
    assert!(err.to_string().contains("Int"), "{err}");
}

/// A behaviour of `Next` over `steps` steps, against `Inv`.
fn behaviour(src: &str, steps: u32) -> Outcome {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    bmc.check(steps, &mut tm).expect("checks")
}

/// A binder's scope ends with the binder, past an `EXCEPT` in an operator
/// inlined under it.
///
/// `@` in `[c EXCEPT ![s] = @ + 1]` is bound in a scope of its own, and that
/// scope was opened without the save `leave_scoped` pops: closing it popped
/// the inlined `Bump`'s save instead, so the scopes came out one frame off.
/// The `\E s` binder's `s` then stayed in force after the `\E`, and
/// `Apply`'s `LET s == r` read it – a name free in the query. The solver
/// chose it, and the trace carried it as if it were a constant: a
/// counterexample (`b = -1`) that "replayed" through the same lowering, on
/// a specification whose invariant holds.
#[test]
fn a_binder_does_not_outlive_an_except_inlined_under_it() {
    let spec = |inv: &str| {
        format!(
            r"
---- MODULE M ----
EXTENDS Naturals
VARIABLES r, b, c
Init == r = 0 /\ b = 0 /\ c = [i \in {{1, 2}} |-> 0]
Bump(s) == c' = [c EXCEPT ![s] = @ + 1] /\ UNCHANGED <<r, b>>
Pick(s) == r = 0 /\ r' = s /\ UNCHANGED <<b, c>>
Apply == /\ r # 0
         /\ LET s == r IN b' = s
         /\ r' = 0 /\ UNCHANGED c
Next == (\E s \in {{1, 2}} : Bump(s) \/ Pick(s)) \/ Apply
Inv == {inv}
====
"
        )
    };
    assert_eq!(
        behaviour(&spec(r"b \in {0, 1, 2}"), 3),
        Outcome::NoViolationWithin(3)
    );
    // `b` does become 2: the reading is not merely weaker.
    assert_eq!(
        behaviour(&spec(r"b \in {0, 1}"), 3),
        Outcome::Violation { step: 2 }
    );
}

/// The same leak hid a violation: the leaked name is one constant for the
/// whole behaviour, so two `Apply` steps could not read two different `r`s,
/// and the behaviour that reaches `seen = {1, 2}` (four steps) was outside
/// the encoding – `NoError` on a violated invariant.
#[test]
fn a_leaked_binder_does_not_hide_a_violation() {
    let src = r"
---- MODULE M ----
EXTENDS Naturals, FiniteSets
VARIABLES r, seen, c
Init == r = 0 /\ seen = {} /\ c = [i \in {1, 2} |-> 0]
Bump(s) == c' = [c EXCEPT ![s] = @ + 1] /\ UNCHANGED <<r, seen>>
Pick(s) == r = 0 /\ r' = s /\ UNCHANGED <<seen, c>>
Apply == /\ r # 0
         /\ LET s == r IN seen' = seen \cup {s}
         /\ r' = 0 /\ UNCHANGED c
Next == (\E s \in {1, 2} : Bump(s) \/ Pick(s)) \/ Apply
Inv == Cardinality(seen) < 2
====
";
    assert_eq!(behaviour(src, 4), Outcome::Violation { step: 4 });
}
