//! A function as a **value** (issue #20): a member of a set, a record field,
//! a key of another function, the range of one. A function is carried through
//! the encoder as a domain term and a graph, and becomes one term – the two
//! under a datatype constructor, `sorts::fun_sort` – wherever a single value
//! is needed, and is unpacked again by every operator that needs the pair.
use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SetupError};

/// Check `inv` of a spec with the given variables and definitions.
fn check(vars: &str, defs: &str, init: &str, inv: &str) -> Result<Outcome, SetupError> {
    check_depth(0, vars, defs, init, inv)
}

/// As [`check`], with the bound: the deadlock pass asks its question at
/// every step `j < depth`, so a stuck state 0 needs a bound of 1.
fn check_depth(
    depth: u32,
    vars: &str,
    defs: &str,
    init: &str,
    inv: &str,
) -> Result<Outcome, SetupError> {
    let src = format!(
        r#"
---- MODULE FunVals ----
EXTENDS Integers, FiniteSets, Apalache
VARIABLE {vars}
{defs}
Init == {init}
Next == TRUE
Inv  == {inv}
====
"#
    );
    let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("has a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare(&spec, module, "Init", "Next", "Inv", &[], &mut tm)?;
    bmc.check(depth, &mut tm)
}

fn holds(vars: &str, defs: &str, init: &str, inv: &str) {
    assert_eq!(
        check(vars, defs, init, inv),
        Ok(Outcome::NoViolationWithin(0)),
        "`{inv}` with `{init}`"
    );
}

const W: &str = concat!(r"\* @type: Set(Int -> Int);", "\n", "w");

/// A set of functions as a state variable's value: enumerated when the
/// domain and codomain are literals, and every function is a member with a
/// domain and a graph.
#[test]
fn a_set_of_functions_is_a_value() {
    let init = r"w = [{1} -> {1, 2}]";
    holds(W, "", init, r"w = [{1} -> {1, 2}]");
    holds(W, "", init, r"Cardinality(w) = 2");
    holds(W, "", init, r"\E f \in w: f[1] = 2");
    holds(
        W,
        "",
        init,
        r"\A f \in w: f[1] \in {1, 2} /\ DOMAIN f = {1}",
    );
    holds(W, "", init, r"\A f \in w: \A g \in w: f[1] = g[1] => f = g");
    // Three keys, two values: eight functions, the bound is 64.
    holds(
        W,
        "",
        r"w = [{1, 2, 3} -> {0, 1}]",
        r"Cardinality(w) = 8 /\ \E f \in w: f[1] = 0 /\ f[2] = 0 /\ f[3] = 0",
    );
}

/// A domain that is a conditional is two function sets under the condition
/// (`EmptyFunctionSet.tla`): `[IF e THEN {} ELSE {1} -> {}]` is `{EmptyFun}`
/// or `{}`.
#[test]
fn a_function_set_over_a_conditional_domain() {
    let vars = concat!("x, y,\n", r"\* @type: Set(Int -> Int);", "\n", "fs");
    holds(
        vars,
        r"Domain(x) == IF x THEN {} ELSE {1}",
        r"x \in BOOLEAN /\ fs = [Domain(x) -> {}]",
        r"[{} -> {1}] = { [z \in {} |-> 1] } /\ (fs = IF x THEN { [z \in {} |-> 1] } ELSE {})",
    );
}

/// The same set, read back: a violation whose state *is* a set of functions
/// decodes into TLA+ functions and replays.
#[test]
fn a_set_of_functions_reads_back() {
    assert_eq!(
        check(W, "", r"w = [{5} -> {1, 2}]", r"\A f \in w: f[5] = 1"),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// `[{} -> T]` is the one empty function; `[S -> {}]` is empty for a
/// non-empty `S` (`EmptyFunctionSet.tla`'s literal halves).
#[test]
fn the_degenerate_function_sets() {
    holds(
        "x",
        "EmptyFun == [x \\in {} |-> 0]",
        "x = 0",
        r"[{} -> {1}] = {EmptyFun} /\ [{} -> {}] = {EmptyFun} /\ [{1} -> {}] = {}",
    );
}

/// A function **of** functions (`Test1226.tla`): the domain's members are
/// function values, compared extensionally and read back as such.
#[test]
fn a_function_of_functions() {
    let vars = concat!(r"\* @type: (Str -> Int) -> Str;", "\n", "funToFun");
    let defs = r#"A == SetAsFun({ <<"a", 2>>, <<"b", 3>>})
C == SetAsFun({ <<"c", 9>>, <<"d", 10>>})"#;
    let init = r#"funToFun = SetAsFun({ <<A, "x">>, <<C, "y">> })"#;
    holds(vars, defs, init, r#"funToFun[A] = "x""#);
    holds(
        vars,
        defs,
        init,
        r#"funToFun[SetAsFun({ <<"b", 3>>, <<"a", 2>>})] = "x""#,
    );
    holds(vars, defs, init, r"DOMAIN funToFun = { A, C }");
    holds(
        vars,
        defs,
        init,
        r#"funToFun = [f \in {A, C} |-> IF f = A THEN "x" ELSE "y"]"#,
    );
}

/// A function keyed by **sets** (`Test1226.tla`'s `intsToInt`): a set is a
/// value too, as a key.
#[test]
fn a_function_keyed_by_sets() {
    let vars = concat!(r"\* @type: Set(Int) -> Int;", "\n", "intsToInt");
    let init = r"intsToInt = SetAsFun({ <<{1, 2}, 3>>, <<{4, 5, 6}, 7>> })";
    holds(
        vars,
        "",
        init,
        r"intsToInt[{1, 2}] = 3 /\ intsToInt[{6, 5, 4}] = 7",
    );
    holds(vars, "", init, r"DOMAIN intsToInt = { {2, 1}, {4, 5, 6} }");
    assert_eq!(
        check(
            vars,
            "",
            init,
            r"\A s \in DOMAIN intsToInt: intsToInt[s] = 3"
        ),
        Ok(Outcome::Violation { step: 0 }),
        "one key maps to 7: a violation, read back through a set key"
    );
}

/// A record with a function field (`Bug540.tla`'s shape): the field is the
/// function value, and its operators apply to it.
#[test]
fn a_record_with_a_function_field() {
    let vars = concat!(r"\* @type: {f: Int -> Int};", "\n", "r");
    // Keys off `1..n`: a function on `1..n` decodes as the sequence it also
    // is, and the replay's structural equality would then compare a tuple
    // with a function – equal in TLA+, not in the evaluator's `Value`.
    let init = r"r = [f |-> [x \in {3, 4} |-> x + 1]]";
    holds(
        vars,
        "",
        init,
        r"r.f[3] = 4 /\ r.f[4] = 5 /\ DOMAIN r.f = {3, 4}",
    );
    holds(vars, "", init, r"r.f[4] = 5");
}

/// A function whose range is a function: the inner domain is carried too.
#[test]
fn a_function_returning_a_function() {
    let vars = concat!(r"\* @type: Int -> (Int -> Int);", "\n", "f");
    let init = r"f = [a \in {0, 2} |-> [b \in {a, a + 3} |-> a * 10 + b]]";
    holds(
        vars,
        "",
        init,
        r"f[2][5] = 25 /\ f[2][2] = 22 /\ DOMAIN f[2] = {2, 5} /\ DOMAIN f[0] = {0, 3}",
    );
}

/// An `Init` that admits no state is a deadlock at state 0, as Apalache
/// reports it (`Verifier_functionComparison.tla`: a function on `{<<"s1">>}`
/// equal to the empty function).
#[test]
fn an_empty_init_is_a_deadlock() {
    let vars = concat!(r"\* @type: Seq(Str) -> <<Str>>;", "\n", "result");
    assert_eq!(
        check_depth(
            1,
            vars,
            "",
            r#"result \in {[x \in {<<"s1">>} |-> <<"s2">>]} /\ result = [x \in {} |-> <<"s3">>]"#,
            "TRUE",
        ),
        Ok(Outcome::Deadlock { step: 0 })
    );
}
