//! The Apalache standard-library operators (issue #16, landed subset).
//!
//! `Apalache.tla`'s operators that lower exactly, per `StandardLibrary`
//! and the `__rewire_*` modules; a user's own definition of the same name
//! still wins. `Guess` is deliberately absent – its module body is a
//! `CHOOSE`, and lowering it would change the semantics silently (see the
//! issue's soundness notes). `Gen` is the generator Apalache's rule makes of
//! it, never its `{}` body (below).

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome};

fn claim(defs: &str, body: &str) -> Outcome {
    let src = format!(
        r#"
---- MODULE Claim ----
EXTENDS Integers, FiniteSets, Apalache
{defs}
VARIABLE x
Init == x = 0
Next == UNCHANGED <<x>>
Inv  == {body}
====
"#
    );
    let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    bmc.check(0, &mut tm).expect("checks")
}

fn holds(defs: &str, body: &str) {
    assert_eq!(
        claim(defs, body),
        Outcome::NoViolationWithin(0),
        "`{body}` with `{defs}`"
    );
}

fn fails(defs: &str, body: &str) {
    assert_eq!(
        claim(defs, body),
        Outcome::Violation { step: 0 },
        "`{body}` with `{defs}`"
    );
}

// ======== the function constructors ========

#[test]
fn the_singleton_function_constructors() {
    holds("", r#"("a" :> 1)["a"] = 1"#);
    // Two keys, two entries.
    holds(
        "",
        r#"LET f == ("a" :> 1) @@ ("b" :> 2) IN f["b"] = 2 /\ f["a"] = 1"#,
    );
    // `@@`'s LEFT side wins where the domains overlap – Apalache's rewire
    // tests the left domain first (`__rewire_tlc_in_apalache.tla:38`), and
    // TLC's module agrees.
    holds("", r#"LET f == ("a" :> 1) @@ ("a" :> 7) IN f["a"] = 1"#);
    fails("", r#"LET f == ("a" :> 1) @@ ("a" :> 7) IN f["a"] = 7"#);
}

// ======== the assignment operator ========

/// `:=` is Apalache's **assignment**, an equality on values – not an alias
/// of `:>`. `Apalache.tla` defines it for TLC as `__x := __e == __x = __e`,
/// and `ToEtcExpr.scala` types `ApalacheOper.assign` `(a, a) => Bool`.
/// Lowered as the one-entry function it was, an assignment inside a formula
/// was replaced by an inert function term: the reproducer below left `seen`
/// unconstrained, and `seen # {3}` – false in every state `Init` produces –
/// was reported violated.
#[test]
fn the_assignment_operator_is_equality() {
    holds("", r#"1 := 1"#);
    fails("", r#"1 := 2"#);
    // The two sides are one type: a function is not what `:=` builds.
    holds("", r#"("a" := "a") /\ ~(1 := 2)"#);

    // An assignment in `Init` constrains the state variable.
    let src = r#"
---- MODULE Assign ----
EXTENDS Integers, FiniteSets, Apalache
VARIABLE
    \* @type: Set(Int);
    seen
Init == \E S \in SUBSET {1, 2}: /\ seen := S
Next == UNCHANGED seen
Inv == seen # {3}
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    assert_eq!(
        bmc.check(0, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(0),
        "`seen := S` under `\\E S \\in SUBSET {{1, 2}}` keeps `seen` inside {{1, 2}}"
    );

    // The primed form in `Next`, as `FoldSetInInit.tla` writes it: the next
    // state's value is the bound one, and no other. With the assignment
    // inert, `seen'` was free and `seen \subseteq {1}` was "violated".
    let src = src
        .replace(
            "Init == \\E S \\in SUBSET {1, 2}: /\\ seen := S",
            "Init == seen = {}",
        )
        .replace(
            "Next == UNCHANGED seen",
            "Next == \\E S \\in {{}, {1}}: /\\ seen' := S",
        )
        .replace("Inv == seen # {3}", "Inv == seen \\subseteq {1}");
    let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    assert_eq!(
        bmc.check(2, &mut tm).expect("checks"),
        Outcome::NoViolationWithin(2),
        "the primed assignment keeps `seen` a subset of the singleton of 1"
    );
    // And the assignment is a constraint, not a tautology: `{}` is not kept.
    let src = src.replace("Inv == seen \\subseteq {1}", "Inv == seen = {}");
    let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    assert_eq!(
        bmc.check(2, &mut tm).expect("checks"),
        Outcome::Violation { step: 1 },
        "the primed assignment can give `seen` the singleton of 1"
    );

    // A user's own definition of the operator still wins (`test44.tla`
    // defines `a := b == <<a, b>>`).
    holds("", r#"LET a := b == <<a, b>> IN (1 := 2) = <<1, 2>>"#);
}

// ======== the hint operators ========

/// `Skolem`, `Expand`, `ConstCardinality` are identity on their argument:
/// Apalache's encoder hints, which this encoder's exact sets make moot.
#[test]
fn the_hint_operators_are_identity() {
    holds("", r"Skolem({1, 2}) = {1, 2}");
    holds("", r"Expand({1, 2}) = {1, 2}");
    holds("", r"ConstCardinality({1, 2}) = {1, 2}");
    fails("", r"Skolem({1, 2}) = {1, 3}");
}

// ======== SetAsFun ========

/// `SetAsFun(S)`: the function mapping each pair's first to its second –
/// Apalache's own rewire, exact through the kernel `CHOOSE` over the set
/// of pairs. The encode gap this used to pin (the domain's tuple members
/// had no scalar form) closed by reifying structural members in
/// `native_set_of`, so both of the issue's claims are assertions again.
#[test]
fn set_as_fun_builds_the_function() {
    // The issue's Inv, verbatim.
    holds("", r#"SetAsFun({<<"a", 1>>, <<"b", 2>>})["a"] = 1"#);
    // And its DOMAIN claim.
    holds(
        "",
        r#"DOMAIN SetAsFun({<<"a", 1>>, <<"b", 2>>}) = {"a", "b"}"#,
    );
    // The function is exact, not approximate: a wrong value is a
    // violation. (An out-of-domain read such as `SetAsFun({<<"a", 1>>})["b"]`
    // is deliberately *not* asserted: TLA+ leaves it undefined, and the
    // encoding's underspecified answer there is a documented choice, not a
    // claim either way.)
    fails("", r#"SetAsFun({<<"a", 1>>, <<"b", 2>>})["a"] = 2"#);
}

// ======== Repeat ========

/// `Repeat(F, N, x)`: N-fold application, literal N only – Apalache's
/// `RepeatRule`, as ONE ordered sequence fold (F need not be commutative).
#[test]
fn repeat_applies_the_operator_n_times() {
    // The issue's own Inv1: F(a,i) = a+1, five times from 0.
    holds(
        "Op(a, i) == a + 1",
        "LET Op2(a, i) == a + 1 IN Repeat(Op2, 5, 0) = 5",
    );
    // And Inv2: F(a,i) = a+i – the step index participates.
    holds("", "LET Op(a, i) == a + i IN Repeat(Op, 5, 0) = 15");
    // A wrong count is a violation, not a decline.
    fails("", "LET Op(a, i) == a + i IN Repeat(Op, 5, 0) = 14");
    // Zero repeats: the value unchanged.
    holds("", "LET Op(a, i) == a + 1 IN Repeat(Op, 0, 41) = 41");
    // A `LAMBDA` works as the operator.
    holds("", r"Repeat(LAMBDA a, i: a * 2, 4, 1) = 16");
}

/// A non-literal count declines by name – Apalache errors on it too, and a
/// symbolic count has no finite unfolding.
#[test]
fn repeat_with_a_symbolic_count_declines() {
    let src = r#"
---- MODULE RepBad ----
EXTENDS Integers, Apalache
VARIABLE n
Init == n \in 1..3
Next == UNCHANGED n
Inv == Repeat(LAMBDA a, i: a + 1, n, 0) = n
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let err = match Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm) {
        Ok(_) => panic!("a symbolic count must not prepare"),
        Err(e) => e,
    };
    assert!(
        err.to_string().contains("literal"),
        "the decline names the literal-count requirement: {err}"
    );
}

// ======== MkSeq ========

/// `MkSeq(N, F) == [i \in 1..N |-> F(i)]`, literal N.
#[test]
fn mk_seq_builds_the_sequence() {
    holds("", r#"LET Id(i) == i IN MkSeq(3, Id) = <<1, 2, 3>>"#);
    holds("", r#"LET Sq(i) == i * i IN MkSeq(3, Sq)[2] = 4"#);
    fails("", r#"LET Id(i) == i IN MkSeq(3, Id) = <<1, 2>>"#);
}

// ======== the never-lowered operators ========

/// `Guess` must NOT lower from its module body: it is a `CHOOSE`
/// (deterministic – *fewer* behaviours than Apalache's nondeterministic
/// pick, which hides violations). It lowers to its own kernel operator,
/// which the encoder reads as the pick; a spec using it never sees the
/// body. (`Gen` is the same, and below it is encoded as Apalache's
/// generator.)
#[test]
fn guess_lowers_to_its_own_operator() {
    let src = r#"
---- MODULE G ----
EXTENDS Integers, Apalache
VARIABLE x
Init == x = 0
Next == UNCHANGED <<x>>
Inv  == LET y == Guess({1, 2}) IN y > 0
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let module = &parsed.module;
    let mut lower = nixie_tla::Lowerer::new();
    lower.add_module(module);
    let inv = lower.lower_named(module, "Inv").expect("lowers");
    let mut names: Vec<String> = Vec::new();
    let mut stack = vec![inv];
    while let Some(t) = stack.pop() {
        match &*t {
            nixie_tla::Kera::Opaque(n, args) => {
                names.push(n.as_str().to_string());
                stack.extend(args.iter().cloned());
            }
            nixie_tla::Kera::Choose { .. } => names.push("CHOOSE".into()),
            other => stack.extend(other.children().into_iter().cloned()),
        }
    }
    assert!(names.contains(&"Guess".to_string()), "{names:?}");
    assert!(!names.contains(&"CHOOSE".to_string()), "{names:?}");
}

// ======== FunAsSeq ========

/// `FunAsSeq(f, len, capacity)`: the function's `1..len` prefix as a
/// sequence – Apalache's own rewire shape, `SubSeq([i \in 1..cap |-> f[i]],
/// 1, len)`, with `SubSeq`'s window arithmetic carrying a symbolic `len`
/// exactly. The two-argument form reads `capacity = len`.
#[test]
fn fun_as_seq_casts_a_function_prefix() {
    // The whole function, as a sequence: reads and length.
    holds(
        "",
        r#"LET s == FunAsSeq([i \in 1..3 |-> 2 * i], 3, 3) IN s[2] = 4"#,
    );
    holds("", r#"Len(FunAsSeq([i \in 1..3 |-> 2 * i], 3, 3)) = 3"#);
    // A prefix: only `1..len` is the sequence, the capacity just bounds it.
    holds(
        "",
        r#"LET s == FunAsSeq([i \in 1..3 |-> 2 * i], 2, 3) IN /\ s[2] = 4 /\ Len(s) = 2"#,
    );
    // The elements are the function's, not placeholders.
    fails("", r#"FunAsSeq([i \in 1..3 |-> 2 * i], 3, 3)[2] = 5"#);
    // The two-argument form: capacity = len.
    holds("", r#"FunAsSeq([i \in 1..3 |-> 7], 3)[3] = 7"#);
}

// ======== the community folds, rewired ========

/// The community modules' folds, exactly as Apalache's `__rewire_*` modules
/// define them: the operator's **right** parameter is the accumulator
/// (`op(x, acc)`), and the function folds read the function's *values*.
/// The `ApaFoldSet` order-independence audit still applies: a non-AC
/// operator over a set is refused, never silently reordered.
#[test]
fn the_community_folds_rewire_with_their_argument_order() {
    // FoldSet: op(x, acc) – right-associative accumulation over a set.
    holds("", r#"FoldSet(LAMBDA x, acc: x + acc, 0, {1, 2, 3}) = 6"#);
    // A sequence fold keeps its order (left fold), so a non-commutative
    // operator is still exact: `((0 - 1) - 2) - 3`, never any other order.
    holds(
        "",
        r#"FoldSeq(LAMBDA x, acc: acc - x, 0, <<1, 2, 3>>) = -6"#,
    );
    // FoldFunction: over the function's values, `op(f[i], acc)`.
    holds(
        "",
        r#"FoldFunction(LAMBDA x, acc: x + acc, 0, [i \in {1, 2} |-> 10 * i]) = 30"#,
    );
    // FoldFunctionOnSet: over the values at the given indices only.
    holds(
        "",
        r#"FoldFunctionOnSet(LAMBDA x, acc: x + acc, 0, [i \in {1, 2, 3} |-> i], {1, 3}) = 4"#,
    );
    // A wrong total is a violation, not a decline.
    fails("", r#"FoldSet(LAMBDA x, acc: x + acc, 0, {1, 2, 3}) = 5"#);
}

// ======== `Gen` and `$CaseNoMatch` ========

/// One module checked from `Init` to `Inv` at `depth`, as the three
/// generator tests need their own variables.
fn module_outcome(src: &str, depth: u32) -> Outcome {
    module_check(src, depth).expect("checks")
}

/// The same check, with a decline kept as the error it is.
fn module_check(src: &str, depth: u32) -> Result<Outcome, Box<dyn std::error::Error>> {
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc =
        Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm).expect("prepares");
    Ok(bmc.check(depth, &mut tm)?)
}

/// `Gen(n)` is an arbitrary value of its type, a different one per
/// occurrence (`Bug2973.tla`): `a = Gen(1)`, `b = Gen(1)`, `a /= b` is
/// satisfiable, so the check has nothing to find.
#[test]
fn gen_is_a_fresh_value_per_occurrence() {
    let out = module_outcome(
        r#"
---- MODULE M ----
EXTENDS Integers, Apalache
\* @type: Int;
VARIABLE a,
\* @type: Int;
        b
Init == /\ a = Gen(1)
        /\ b = Gen(1)
        /\ a /= b
Next == UNCHANGED <<a, b>>
Inv == a /= b
====
"#,
        1,
    );
    assert_eq!(out, Outcome::NoViolationWithin(1));
}

/// A set from `Gen(n)` has at most `n` members: `Cardinality(s) <= n` holds
/// and `s = {1, 2, 3}` with `n = 2` is refuted – by the bound, not by a
/// decline.
#[test]
fn gen_of_a_set_respects_its_bound() {
    let src = |bound: usize, inv: &str| {
        format!(
            r#"
---- MODULE M ----
EXTENDS Integers, FiniteSets, Apalache
\* @type: Set(Int);
VARIABLE s
Init == s = Gen({bound})
Next == UNCHANGED s
Inv == {inv}
====
"#
        )
    };
    assert_eq!(
        module_outcome(&src(2, r"Cardinality(s) <= 2"), 0),
        Outcome::NoViolationWithin(0)
    );
    assert_eq!(
        module_outcome(&src(2, r"s = {1, 2, 3}"), 0),
        Outcome::Violation { step: 0 },
        "three members are not a two-wide generator's set"
    );
    // A generator over a variable the inference left unannotated has an
    // open type: no values to generate, and a decline that says so.
    let unannotated = module_check(
        r#"
---- MODULE M ----
EXTENDS Integers, FiniteSets, Apalache
VARIABLE s
Init == s = Gen(3)
Next == UNCHANGED s
Inv == s = {}
====
"#,
        0,
    )
    .expect_err("an open type has no generator");
    assert!(
        unannotated.to_string().contains("annotate"),
        "{unannotated}"
    );
    // And the empty set is among a generator's sets of width 3, so the
    // invariant that it is empty holds.
    // The empty set is not the only set a generator makes: `s = {}` as an
    // invariant is violated by any non-empty one.
    assert_eq!(
        module_outcome(&src(3, r"s = {}"), 0),
        Outcome::Violation { step: 0 }
    );
    assert_eq!(
        module_outcome(&src(3, r"Cardinality(s) <= 3"), 0),
        Outcome::NoViolationWithin(0)
    );
}

/// A function from `Gen(n)` has at most `n` points, and the empty function
/// is among them (`Bug3158.tla`): `DOMAIN fun /= {}` fails at step 0, with a
/// trace that replays – the generator is some value, and the trace's is one.
#[test]
fn gen_of_a_function_may_be_empty() {
    let out = module_outcome(
        r#"
---- MODULE M ----
EXTENDS Integers, Apalache
\* @type: Int -> Int;
VARIABLE fun
Init == fun = Gen(4)
Next == UNCHANGED fun
Inv == DOMAIN fun /= {}
====
"#,
        0,
    );
    assert_eq!(out, Outcome::Violation { step: 0 });
}

/// A `CASE` with no `OTHER` closes with `$CaseNoMatch` (Sany's own
/// spelling): one unknown value of the arms' sort. Where no state reaches
/// the unmatched arm (`CaseNoOther.tla`) the check is the oracle's `NoError`;
/// where one does, the step is undefined in TLA+, and the replay says so.
#[test]
fn a_case_without_other_is_one_unknown_value() {
    let src = |init: &str| {
        format!(
            r#"
---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == {init}
Next == x' = CASE x = 0 -> 1
               [] x = 1 -> 2
               [] x = 2 -> 0
Inv == x \in {{0, 1, 2, 5}}
====
"#
        )
    };
    assert_eq!(
        module_outcome(&src("x \\in {0, 1, 2}"), 10),
        Outcome::NoViolationWithin(10)
    );
    // The step out of the arms is undefined in TLA+: the solver's candidate
    // (`x'` anything) is read back, and the replay cannot evaluate it.
    assert!(
        matches!(module_outcome(&src("x = 5"), 1), Outcome::Unknown(_)),
        "the unmatched arm's value is no TLA+ behaviour, so the trace does not replay"
    );
}

/// `Guess(S)` is a fresh member of `S` (`TestSets.tla`'s own tests): a
/// singleton's guess is its member, a filter's guess is in the filter, and
/// a guess of the empty set is Apalache's default value of the type, the
/// same at every occurrence – `x <= 0 \/ x > 0` with `x == Guess({})` holds
/// for `0`, and would fail for two different arbitrary values.
#[test]
fn guess_is_a_fresh_member_or_the_default() {
    holds("", r"LET x == Guess({ 3 }) IN x = 3");
    holds("", r"LET x == Guess({1, 2}) IN x \in {1, 2}");
    holds(
        "",
        r#"LET S == Guess({ T \in { {2, 6, 3}, {1, 3, 5, 7} }: 3 \in T })
           IN S \in { {2, 6, 3}, {1, 3, 5, 7} }
           \* a member of the filter's spelling is a member of the literal's"#,
    );
    // An empty filter has the type's default at every occurrence.
    holds(
        "",
        r"LET x == Guess({ i \in {1, 2}: i = 3 }) IN x <= 0 \/ x > 0",
    );
    holds("", r"LET x == Guess({ i \in {1, 2}: i = 3 }) IN x = 0");
    // A guess is *some* member: an assertion that pins it to one of two is
    // violated by the other – and that candidate does not replay, since the
    // replay's pick is the smallest member: `Unknown`, never a false `Error`.
    assert!(matches!(
        claim("", r"LET x == Guess({1, 2}) IN x = 1"),
        Outcome::Unknown(_)
    ));
}

/// Two spellings of one set are one term: `{2, 6} \cup {3}`, `{2, 6, 3}`
/// and `{3, 2, 6}` build the same union in one canonical order, so a set
/// variable pinned to one and asked about the other is decided, not left to
/// an equality atom nothing relates.
#[test]
fn a_set_has_one_spelling() {
    holds(
        "",
        r"LET s == {2, 6} \cup {3} IN s = {2, 6, 3} /\ s = {3, 2, 6} /\ 2 \in s /\ 6 \in s /\ 3 \in s",
    );
    holds(
        "",
        r"LET s == {<<1, 2>>, <<3, 4>>} IN s \ {<<1, 2>>} = {<<3, 4>>}",
    );
}
