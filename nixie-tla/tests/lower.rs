//! Lowering the surface tree to the KerA kernel.

use nixie_tla::kera::{ArithOp, Kera, KeraRef, SetOp};
use nixie_tla::{LowerErrorKind, Lowerer};
use nixie_tla_syntax::parse_file;

/// Lower the named definition of a one-module spec.
fn lower(src: &str, name: &str) -> std::sync::Arc<Kera> {
    let parsed = match parse_file(src) {
        Ok(p) => p,
        Err(e) => panic!("parse failed: {e}"),
    };
    let module = parsed.module;
    let mut low = Lowerer::new();
    low.add_module(&module);
    match low.lower_named(&module, name) {
        Ok(k) => k,
        Err(e) => panic!("lowering {name} failed: {e}"),
    }
}

fn lower_err(src: &str, name: &str) -> LowerErrorKind {
    let parsed = parse_file(src).expect("parses");
    let module = parsed.module;
    let mut low = Lowerer::new();
    low.add_module(&module);
    match low.lower_named(&module, name) {
        Ok(k) => panic!("expected {name} to be rejected, got {k:?}"),
        Err(e) => e.kind,
    }
}

fn module(body: &str) -> String {
    format!("---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nCONSTANT N\n{body}\n====\n")
}

/// Render a kernel term compactly, for shape assertions.
fn show(k: &Kera) -> String {
    match k {
        Kera::Var(n) => n.to_string(),
        Kera::Prime(a) => format!("{}'", show(a)),
        Kera::Int(v) => v.clone(),
        Kera::Str(s) => format!("{:?}", s.as_str()),
        Kera::Bool(b) => b.to_string(),
        Kera::Not(a) => format!("~{}", show(a)),
        Kera::And(xs) => format!("({})", join(xs, " /\\ ")),
        Kera::Or(xs) => format!("({})", join(xs, " \\/ ")),
        Kera::Ite(c, t, e) => format!("IF {} THEN {} ELSE {}", show(c), show(t), show(e)),
        Kera::Forall { var, set, body } => format!("\\A {var} \\in {}: {}", show(set), show(body)),
        Kera::Exists { var, set, body } => format!("\\E {var} \\in {}: {}", show(set), show(body)),
        Kera::Choose { var, set, body } => {
            format!("CHOOSE {var} \\in {}: {}", show(set), show(body))
        }
        Kera::ChooseUnbounded { var, body } => format!("CHOOSE {var}: {}", show(body)),
        Kera::Eq(a, b) => format!("{} = {}", show(a), show(b)),
        Kera::In(a, b) => format!("{} \\in {}", show(a), show(b)),
        Kera::SetEnum(xs) => format!("{{{}}}", join(xs, ", ")),
        Kera::Filter { var, set, pred } => {
            format!("{{{var} \\in {}: {}}}", show(set), show(pred))
        }
        Kera::Map { var, set, expr } => format!("{{{} : {var} \\in {}}}", show(expr), show(set)),
        Kera::SetBin(op, a, b) => format!("{} {} {}", show(a), op.as_str(), show(b)),
        Kera::Powerset(a) => format!("SUBSET {}", show(a)),
        Kera::BigUnion(a) => format!("UNION {}", show(a)),
        Kera::Range(a, b) => format!("{}..{}", show(a), show(b)),
        Kera::Times(xs) => join(xs, " \\X "),
        Kera::FunDef { var, set, body } => {
            format!("[{var} \\in {} |-> {}]", show(set), show(body))
        }
        Kera::Fold(it) => {
            let nixie_tla::kera::Fold {
                over,
                acc,
                elem,
                base,
                collection,
                body,
            } = &**it;
            let name = match over {
                nixie_tla::kera::FoldOver::Set => "ApaFoldSet",
                nixie_tla::kera::FoldOver::SeqLeft => "ApaFoldSeqLeft",
            };
            format!(
                "{name}(LAMBDA {acc}, {elem}: {}, {}, {})",
                show(body),
                show(base),
                show(collection)
            )
        }
        Kera::RecFun(it) => {
            let nixie_tla::kera::RecFun {
                name,
                var,
                set,
                body,
            } = &**it;
            format!("{name}[{var} \\in {}] == {}", show(set), show(body))
        }
        Kera::FunApp(f, a) => format!("{}[{}]", show(f), show(a)),
        Kera::Domain(a) => format!("DOMAIN {}", show(a)),
        Kera::Except { fun, index, value } => format!(
            "[{} EXCEPT ![{}] = {}]",
            show(fun),
            show(index),
            show(value)
        ),
        Kera::FunSet { set, cod } => format!("[{} -> {}]", show(set), show(cod)),
        Kera::Tuple(xs) => format!("<<{}>>", join(xs, ", ")),
        Kera::Record(fs) => format!(
            "[{}]",
            fs.iter()
                .map(|(k, v)| format!("{k} |-> {}", show(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Kera::RecordSet(fs) => format!(
            "[{}]",
            fs.iter()
                .map(|(k, v)| format!("{k} : {}", show(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Kera::Arith(op, a, b) => format!("{} {} {}", show(a), op.as_str(), show(b)),
        Kera::Neg(a) => format!("-{}", show(a)),
        Kera::Cmp(op, a, b) => format!("{} {} {}", show(a), op.as_str(), show(b)),
        Kera::Opaque(n, args) if args.is_empty() => format!("{n}"),
        Kera::Opaque(n, args) => format!("{n}({})", join(args, ", ")),
        Kera::Variant { tag, value } => format!("{tag}({})", show(value)),
        Kera::VariantTag(v) => format!("tag({})", show(v)),
        Kera::VariantGet { tag, value, .. } => format!("get[{tag}]({})", show(value)),
        Kera::VariantFilter { tag, set } => format!("filter[{tag}]({})", show(set)),
        Kera::RecCall { name, args } => format!("rec {name}({})", join(args, ", ")),
        Kera::Enabled(a) => format!("ENABLED {}", show(a)),
        Kera::Value(v) => format!("{v}"),
        Kera::Memo { body, .. } => show(body),
        Kera::Let { var, value, body } => {
            format!("LET {var} == {} IN {}", show(value), show(body))
        }
    }
}

fn join(xs: &[std::sync::Arc<Kera>], sep: &str) -> String {
    xs.iter().map(|x| show(x)).collect::<Vec<_>>().join(sep)
}

// ======== basics ========

#[test]
fn literals_and_names() {
    assert_eq!(show(&lower(&module("A == x"), "A")), "x");
    assert_eq!(show(&lower(&module("A == x'"), "A")), "x'");
    assert_eq!(show(&lower(&module("A == 42"), "A")), "42");
    assert_eq!(show(&lower(&module("A == \"hi\""), "A")), "\"hi\"");
}

#[test]
fn based_numerals_are_exact() {
    // A 96-bit literal: truncating through `u64` would lose it, and
    // `spec/system/term-language.md` §3.7 is explicit that wide values stay exact.
    let src = module("A == \\hFFFFFFFFFFFFFFFFFFFFFFFF");
    assert_eq!(
        show(&lower(&src, "A")),
        "79228162514264337593543950335",
        "2^96 - 1 must survive lowering exactly"
    );
    assert_eq!(show(&lower(&module("A == \\b1011"), "A")), "11");
    assert_eq!(show(&lower(&module("A == \\o777"), "A")), "511");
}

#[test]
fn propositional_and_arithmetic() {
    assert_eq!(show(&lower(&module("A == x /\\ y"), "A")), "(x /\\ y)");
    assert_eq!(show(&lower(&module("A == x => y"), "A")), "(~x \\/ y)");
    assert_eq!(show(&lower(&module("A == x /= y"), "A")), "~x = y");
    assert_eq!(show(&lower(&module("A == x \\notin y"), "A")), "~x \\in y");
    assert!(matches!(
        lower(&module("A == x + 1"), "A").as_ref(),
        Kera::Arith(ArithOp::Add, _, _)
    ));
}

#[test]
fn set_operations_survive_lowering() {
    // Deliberately NOT expanded into comprehensions: Nixie has a set theory,
    // and expanding here would destroy the structure it needs (design doc O3).
    assert!(matches!(
        lower(&module("A == x \\cup y"), "A").as_ref(),
        Kera::SetBin(SetOp::Union, _, _)
    ));
    assert!(matches!(
        lower(&module("A == x \\cap y"), "A").as_ref(),
        Kera::SetBin(SetOp::Intersect, _, _)
    ));
    assert!(matches!(
        lower(&module("A == SUBSET x"), "A").as_ref(),
        Kera::Powerset(_)
    ));
    // `\subseteq` is the exception: it is a quantifier in every encoding.
    assert!(matches!(
        lower(&module("A == x \\subseteq y"), "A").as_ref(),
        Kera::Forall { .. }
    ));
}

// ======== desugaring ========

#[test]
fn case_becomes_nested_ite() {
    let k = lower(
        &module("A == CASE x = 1 -> 10 [] x = 2 -> 20 [] OTHER -> 30"),
        "A",
    );
    assert_eq!(show(&k), "IF x = 1 THEN 10 ELSE IF x = 2 THEN 20 ELSE 30");
}

#[test]
fn case_without_other_is_marked_not_defaulted() {
    // TLA+ leaves a `CASE` with no matching arm undefined. Inventing a value
    // here would be exactly the fabrication `spec/system/verification.md` §2.4
    // forbids.
    let k = lower(&module("A == CASE x = 1 -> 10"), "A");
    assert!(show(&k).contains("$CaseNoMatch"), "got {}", show(&k));
}

#[test]
fn unchanged_expands_componentwise() {
    assert_eq!(show(&lower(&module("A == UNCHANGED x"), "A")), "x' = x");
    assert_eq!(
        show(&lower(&module("A == UNCHANGED <<x, y>>"), "A")),
        "(x' = x /\\ y' = y)"
    );
    // A tuple in the tuple is taken apart in its place.
    for a in [
        "A == UNCHANGED <<<<x, 1>>, y>>",
        "K == <<x, 1>>\nA == UNCHANGED <<K, y>>",
    ] {
        assert_eq!(
            show(&lower(&module(a), "A")),
            "(x' = x /\\ 1' = 1 /\\ y' = y)"
        );
    }
}

#[test]
fn record_fields_become_function_application() {
    assert_eq!(show(&lower(&module("A == x.fld"), "A")), "x[\"fld\"]");
    // Record fields are sorted so that two orders compare equal.
    let a = lower(&module("A == [p |-> 1, q |-> 2]"), "A");
    let b = lower(&module("A == [q |-> 2, p |-> 1]"), "A");
    assert_eq!(a, b);
}

#[test]
fn except_paths_nest_and_bind_at() {
    let k = lower(&module("A == [x EXCEPT ![1] = @ + 1]"), "A");
    assert_eq!(show(&k), "[x EXCEPT ![1] = x[1] + 1]");

    // A two-step path becomes nested updates, with `@` the full path.
    let k = lower(&module("A == [x EXCEPT ![1][2] = @]"), "A");
    assert_eq!(show(&k), "[x EXCEPT ![1] = [x[1] EXCEPT ![2] = x[1][2]]]");

    // Field steps and multiple updates.
    let k = lower(&module("A == [x EXCEPT !.a = 1, ![2] = 3]"), "A");
    assert_eq!(
        show(&k),
        "[[x EXCEPT [\"a\"] = 1] EXCEPT ![2] = 3]".replace("[\"a\"]", "![\"a\"]")
    );
}

#[test]
fn multi_bound_quantifiers_nest() {
    let k = lower(&module("A == \\A i, j \\in 1..N : i = j"), "A");
    let s = show(&k);
    assert_eq!(s.matches("\\A").count(), 2, "two binders: {s}");
    assert!(s.contains("1..N"));
}

#[test]
fn tuple_patterns_are_projected() {
    let k = lower(&module("A == \\E <<p, q>> \\in x : p = q"), "A");
    let s = show(&k);
    assert!(s.contains("[1]") && s.contains("[2]"), "got {s}");
}

#[test]
fn multi_variable_function_constructor_uses_a_product() {
    let k = lower(&module("A == [i \\in 1..2, j \\in 1..3 |-> i + j]"), "A");
    let s = show(&k);
    assert!(s.contains("\\X"), "domain is a product: {s}");
    assert!(s.contains("[1]") && s.contains("[2]"), "projected: {s}");
}

// ======== inlining ========

#[test]
fn definitions_are_inlined() {
    let k = lower(&module("Limit == 10\nA == x < Limit"), "A");
    assert_eq!(show(&k), "x < 10");
}

#[test]
fn parameterised_definitions_are_inlined() {
    let k = lower(&module("Add(a, b) == a + b\nA == Add(x, 1)"), "A");
    assert_eq!(show(&k), "x + 1");
}

#[test]
fn let_definitions_are_inlined_and_scoped() {
    let k = lower(&module("A == LET z == x + 1 IN z * z"), "A");
    assert_eq!(show(&k), "x + 1 * x + 1");
    // The LET name does not leak past its body: the inner `z` inlines to 1,
    // while the outer one is an ordinary free name (an undeclared name is a
    // constant as far as the kernel is concerned).
    let k = lower(&module("A == (LET z == 1 IN z) + z"), "A");
    assert_eq!(show(&k), "1 + z");
}

#[test]
fn user_defined_operator_symbols_are_inlined() {
    // `a \oplus b == …` registers under its spelling; consulting the built-in
    // table first meant every spec defining an infix operator failed.
    let k = lower(&module("a \\oplus b == a + b\nA == x \\oplus 1"), "A");
    assert_eq!(show(&k), "x + 1");
}

#[test]
fn higher_order_arguments_are_bound_as_operators() {
    let src =
        module("Apply2(F(_,_), a, b) == F(a, b)\nPlus(p, q) == p + q\nA == Apply2(Plus, x, 1)");
    assert_eq!(show(&lower(&src, "A")), "x + 1");

    let src = module("Apply2(F(_,_), a, b) == F(a, b)\nA == Apply2(LAMBDA p, q : p * q, x, 2)");
    assert_eq!(show(&lower(&src, "A")), "x * 2");
}

#[test]
fn inlining_cannot_capture_an_argument() {
    // Every binder is renamed on the way down, so the argument's `i` cannot be
    // captured by the `i` the body binds.
    let src = module("F(v) == \\A i \\in 1..N : v = i\nA == F(i)");
    let s = show(&lower(&src, "A"));
    assert!(
        s.contains("\\A i#"),
        "the body's binder must be renamed: {s}"
    );
    assert!(
        s.contains("i = i#") || s.contains("i ="),
        "the argument's free `i` must survive unrenamed: {s}"
    );
}

#[test]
fn function_definitions_expand_at_use_sites() {
    let k = lower(&module("f[i \\in 1..N] == i + 1\nA == f[2]"), "A");
    assert_eq!(
        show(&k),
        "[i# \\in 1..N |-> i# + 1][2]".replace("i#", "i#1")
    );
}

// ======== rejections ========

#[test]
fn spec_structure_is_rejected_by_name() {
    for (body, want) in [
        // The action inside is reached first, so either name is a correct
        // report; both are spec structure rather than kernel expressions.
        ("A == [][x' = x]_x", "action"),
        ("A == <>(x = 1)", "temporal"),
        ("A == WF_x(x' = x)", "fairness"),
        ("A == ENABLED (x' = x)", "enabled"),
        ("A == \\A i : i = i", "unbounded"),
    ] {
        let e = lower_err(&module(body), "A");
        let LowerErrorKind::Unsupported { construct, .. } = &e else {
            panic!("expected Unsupported for {body}, got {e:?}");
        };
        assert!(
            construct.to_lowercase().contains(want),
            "for {body}: expected a message naming {want}, got {construct}"
        );
    }
}

#[test]
fn arity_mismatch_is_reported() {
    let e = lower_err(&module("Add(a, b) == a + b\nA == Add(1)"), "A");
    assert!(matches!(e, LowerErrorKind::Arity { .. }), "got {e:?}");
}

#[test]
fn recursive_inlining_is_bounded() {
    // A recursive operator has no finite unfolding; the limit must be a
    // diagnostic, not a hang or a stack overflow.
    let src = module("RECURSIVE F(_)\nF(n) == F(n)\nA == F(1)");
    let parsed = parse_file(&src).expect("parses");
    let m = parsed.module;
    let mut low = Lowerer::new().with_max_inline_depth(16);
    low.add_module(&m);
    let e = low.lower_named(&m, "A").map(|_| ()).unwrap_err();
    assert!(
        matches!(e.kind, LowerErrorKind::InlineLimit { .. }),
        "got {:?}",
        e.kind
    );
}

#[test]
fn standard_module_operators_are_carried_not_dropped() {
    // `\o` is sequence concatenation from `Sequences`; there is no kernel node
    // for it, so it is recorded by name for the encoder rather than rejected
    // or silently discarded.
    let k = lower(&module("A == x \\o y"), "A");
    assert_eq!(show(&k), "\\o(x, y)");
}

#[test]
fn deep_input_does_not_overflow_the_stack() {
    let depth = 2000;
    let body = format!("A == {}x{}", "(".repeat(depth), ")".repeat(depth));
    let src = module(&body);
    let parsed = parse_file(&src);
    // The parser's own depth limit may fire first; either way there is a
    // diagnostic rather than a crash.
    if let Ok(p) = parsed {
        let m = p.module;
        let mut low = Lowerer::new();
        low.add_module(&m);
        let _ = low.lower_named(&m, "A");
    }
}

/// A built-in operator symbol passed as an operator argument (issue #19):
/// `FooBar(7, +)` – the symbol keeps its exact meaning through the infix
/// table, and only unambiguously-binary symbols are accepted, so unary
/// minus cannot arrive here as a mis-typed `-`.
#[test]
fn a_builtin_operator_symbol_is_an_operator_argument() {
    let src = r#"
---- MODULE Bop ----
EXTENDS Integers
FooBar(a, Op(_,_)) == Op(a, 0)
A == FooBar(7, +)
B == FooBar(6, *)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let a = low.lower_named(module, "A").expect("lowers");
    let b = low.lower_named(module, "B").expect("lowers");
    // `7 + 0` and `6 * 0`: the applications of the bound symbol are the
    // infix forms, not opaque names.
    use nixie_tla::kera::Kera;
    let has_op = |t: &nixie_tla::KeraRef, op: &str| {
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if !seen.insert(std::sync::Arc::as_ptr(x)) {
                continue;
            }
            if let Kera::Arith(which, _, _) = x.as_ref()
                && std::mem::discriminant(which)
                    == std::mem::discriminant(&if op == "+" {
                        nixie_tla::kera::ArithOp::Add
                    } else {
                        nixie_tla::kera::ArithOp::Mul
                    })
            {
                return true;
            }
            stack.extend(x.as_ref().children());
        }
        false
    };
    assert!(has_op(&a, "+"), "A lowers through `+`");
    assert!(has_op(&b, "*"), "B lowers through `*`");
}

/// A nested module is registered and instantiable (issue #19): `Rec12`'s
/// `I == INSTANCE inner` with `inner` declared inside the same file.
#[test]
fn a_nested_module_is_instantiable() {
    let src = r#"
---- MODULE Nest ----
EXTENDS Integers
---- MODULE inner ----
Double(x) == x * 2
====
I == INSTANCE inner
A == I!Double(21)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let a = low.lower_named(module, "A").expect("lowers");
    // 21 * 2, not an opaque instance reference.
    use nixie_tla::kera::Kera;
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![&a];
    let mut found = false;
    while let Some(x) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Arith(nixie_tla::kera::ArithOp::Mul, _, _) = x.as_ref() {
            found = true;
        }
        stack.extend(x.as_ref().children());
    }
    assert!(found, "I!Double(21) lowers through the module body");
}

/// An unresolvable `INSTANCE` target is reported by name, never silently
/// dropped (issue #19: "a missing INSTANCE target is an error"). The
/// lowerer records it in `missing_instances()` – which `Bmc::prepare`
/// turns into a hard error – and a use of the instance fails by name
/// rather than resolving to something else.
#[test]
fn a_missing_instance_target_is_an_error() {
    let src = r#"
---- MODULE NoInst ----
EXTENDS Integers
I == INSTANCE nowhere_at_all
A == I!F(1)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let missing = low.missing_instances();
    assert_eq!(missing.len(), 1, "exactly the one unresolvable instance");
    assert_eq!(missing[0].0, "nowhere_at_all", "named by module");
    // And the use fails by name, not by resolving to something else.
    let err = low
        .lower_named(module, "A")
        .expect_err("the use cannot lower");
    assert!(err.to_string().contains("I!F"), "{err}");
}

/// A recursive operator's depth-limit hit is a **recursion** diagnostic
/// (issue #19), not a depth one – Apalache dropped recursive operators, and
/// the message says what to do instead.
#[test]
#[should_panic(expected = "recursive operator")]
fn a_recursive_operator_names_recursion() {
    let src = r#"
---- MODULE Rec ----
EXTENDS Integers
RECURSIVE F(_)
F(x) == IF x < 1 THEN x ELSE 1 + F(x - 1)
A == F(10)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let _ = low.lower_named(module, "A").expect("must not lower");
}

/// A user-defined operator symbol passed as an operator argument, and a
/// parameter spelled as an operator symbol applied infix in the body
/// (issue #43): `Foo(a, _--_) == a -- 0` with `a ++ b == a + b` defined –
/// `Foo(7, ++)` must inline the user's `++`, `Foo(7, +)` the built-in `+`.
#[test]
fn a_user_defined_operator_symbol_binds_as_an_argument() {
    let src = r#"
---- MODULE UserSym ----
EXTENDS Integers
a ++ b == a + b
Foo(a, _--_) == a -- 0
A == Foo(7, ++)
B == Foo(7, +)
C == Foo(7, LAMBDA x, y: x * y)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    use nixie_tla::kera::{ArithOp, Kera};
    // `Foo(7, ++)`: the body `a -- 0` inlines the user's `++`, i.e. `7 + 0`.
    let a = low.lower_named(module, "A").expect("A lowers");
    assert!(
        matches!(a.as_ref(), Kera::Arith(ArithOp::Add, _, _)) || contains_arith(&a, ArithOp::Add),
        "A is an add: {:?}",
        a
    );
    // `Foo(7, +)`: the built-in symbol, `7 + 0`.
    let b = low.lower_named(module, "B").expect("B lowers");
    assert!(contains_arith(&b, ArithOp::Add), "B is an add: {:?}", b);
    // `Foo(7, LAMBDA x, y: x * y)`: the LAMBDA body, `7 * 0`.
    let c = low.lower_named(module, "C").expect("C lowers");
    assert!(contains_arith(&c, ArithOp::Mul), "C is a mul: {:?}", c);
    // And none of them leaves an opaque `--` behind – the bug was exactly
    // that `--` fell through to an opaque node the encoder had to decline.
    for t in [&a, &b, &c] {
        assert!(!contains_opaque(t, "--"), "no opaque `--` in {t:?}");
    }
}

/// An operator-symbol parameter shadows a module-level definition of the
/// same spelling – the same rule named parameters already follow.
#[test]
fn an_operator_symbol_parameter_shadows_a_module_level_symbol() {
    let src = r#"
---- MODULE Shadow ----
EXTENDS Integers
a ** b == a - b
Foo(a, _**_) == a ** 0
A == Foo(7, LAMBDA x, y: x * y)
====
"#;
    let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
    let spec = nixie_tla_syntax::LoadedSpec::single(parsed);
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let a = low.lower_named(module, "A").expect("A lowers");
    assert!(contains_arith(&a, ArithOp::Mul), "the LAMBDA wins: {a:?}");
    assert!(
        !contains_arith(&a, ArithOp::Sub),
        "not the module-level `**`"
    );
}

/// Does `t` contain an arithmetic node with operator `op`?
fn contains_arith(t: &nixie_tla::KeraRef, op: nixie_tla::kera::ArithOp) -> bool {
    use std::collections::HashSet;
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Arith(which, _, _) = x.as_ref()
            && std::mem::discriminant(which) == std::mem::discriminant(&op)
        {
            return true;
        }
        stack.extend(x.as_ref().children());
    }
    false
}

/// Does `t` contain an opaque node named `name`?
fn contains_opaque(t: &nixie_tla::KeraRef, name: &str) -> bool {
    use std::collections::HashSet;
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Opaque(n, _) = x.as_ref()
            && n.to_string() == name
        {
            return true;
        }
        stack.extend(x.as_ref().children());
    }
    false
}

/// Two `\subseteq` in one formula are two quantifiers with two variables. The
/// expansion used to mint a fixed binder (`sub#0`) for every occurrence, so a
/// specification with two subset relations failed the binder-uniqueness
/// invariant at the checker – `Next` could not be lowered – and was declined
/// as a whole: `bosco.tla`, `EnvironmentController.tla` and 20-odd more
/// configurations in the corpus.
#[test]
fn each_subseteq_expansion_gets_its_own_binder() {
    let src = module(
        r#"
S == {1, 2}
Both == S \subseteq S /\ {1} \subseteq S
Nested == \A t \in {S} : t \subseteq S /\ S \subseteq t
"#,
    );
    for name in ["Both", "Nested"] {
        let k = lower(&src, name);
        assert!(
            nixie_tla::lower::binder_uniqueness(&k).is_ok(),
            "{name}: {k:?}"
        );
    }
    // And the expansion is still the quantifier it always was, with the two
    // binders distinct: every `\A sub#N` binding in the term has its own N.
    let k = show(&lower(&src, "Both"));
    let bound: Vec<&str> = k
        .split(r"\A sub#")
        .skip(1)
        .map(|rest| rest.split(' ').next().unwrap_or(""))
        .collect();
    assert_eq!(bound.len(), 2, "{k}");
    assert_ne!(bound[0], bound[1], "{k}");
}

/// A definition calling an operator twice on arguments that are equal but
/// lowered apart doubles at every level: the memo on an argument's identity
/// misses both, and this is the budget's own case. A model's `Next` – a
/// product of a score of actions over a set of tasks – takes more than a
/// hundred thousand steps, where the budget stood; fourteen levels of the
/// doubling take as many and lower now; sixteen are past the million, and
/// the walk is still stopped, and promptly.
#[test]
fn a_large_next_lowers_and_a_blow_up_is_stopped_promptly() {
    let doubling = |levels: usize| {
        let mut src = String::from("Init == x = 0\nL0(x) == x + 1\n");
        for i in 1..=levels {
            src.push_str(&format!(
                "L{i}(x) == L{}(x + 0) + L{}(x + 0)\n",
                i - 1,
                i - 1
            ));
        }
        src.push_str(&format!("Next == x' = L{levels}(x)\n"));
        module(&src)
    };
    let next = lower(&doubling(14), "Next");
    assert!(show(&next).starts_with("x' ="), "{}", show(&next));

    let started = std::time::Instant::now();
    assert!(matches!(
        lower_err(&doubling(16), "Next"),
        LowerErrorKind::BudgetExhausted { limit: 1_000_000 }
    ));
    assert!(
        started.elapsed() < std::time::Duration::from_secs(20),
        "the refusal took {:?}",
        started.elapsed()
    );
}

/// Definitions nested seventy deep along one path – a big model's path
/// from `Next` to a string, unremarkable – lower. The limit is the guard
/// against a definition that inlines itself, and it still stops one (the
/// test above sets it to sixteen); at sixty-four it stopped these.
#[test]
fn definitions_nested_seventy_deep_lower() {
    let src = module(&format!(
        "Init == x = 0\nC0 == 0\n{}\nNext == x' = C69\n",
        (1..70)
            .map(|i| format!("C{i} == C{} + 1\n", i - 1))
            .collect::<String>()
    ));
    assert!(
        show(&lower(&src, "Next")).starts_with("x' ="),
        "seventy deep"
    );
}

/// Lower the named definition of a one-module spec with the `LET` bindings
/// kept, as the explicit-state engine lowers.
fn lower_bound(src: &str, name: &str) -> std::sync::Arc<Kera> {
    let parsed = match parse_file(src) {
        Ok(p) => p,
        Err(e) => panic!("parse failed: {e}"),
    };
    let module = parsed.module;
    let mut low = Lowerer::new().with_let_bindings();
    low.add_module(&module);
    match low.lower_named(&module, name) {
        Ok(k) => k,
        Err(e) => panic!("lowering {name} failed: {e}"),
    }
}

/// Whether a kernel term reads the variable `n` anywhere.
fn reads(k: &Kera, n: &str) -> bool {
    let mut stack: Vec<std::sync::Arc<Kera>> = vec![std::sync::Arc::new(k.clone())];
    while let Some(t) = stack.pop() {
        if let Kera::Var(v) = t.as_ref()
            && v.as_str() == n
        {
            return true;
        }
        stack.extend(t.as_ref().children().cloned());
    }
    false
}

// ======== an argument is read once ========

/// An operator application is inlined by re-lowering the body with its
/// parameters bound to the lowered arguments. An argument whose evaluation
/// allocates, branches or iterates – a constructor, an `EXCEPT`, an `IF`, a
/// quantifier, a `CHOOSE`, a call – was spliced into the body at every read
/// of the parameter, and evaluated at every read: an operator taking
/// `[s EXCEPT …]` and reading its parameter ten times evaluated the
/// `EXCEPT` ten times. With
/// the bindings kept such an argument is bound as a `LET`, which the body
/// forces on its first read. An argument that is a read, or arithmetic or
/// an application over reads, is spliced in as before: a handful of steps
/// wherever it stands, less than a binding costs. Without the bindings (the
/// encoder declines a `LET`) every argument is spliced in.
#[test]
fn an_argument_that_allocates_is_bound_once_not_spliced_into_every_read() {
    let src = module(
        "F(a, b) == a \\cup a \\cup b\nA == F({x}, {2})\nB == F(x, x + 1)\nC == F(x[1], y.x)\n",
    );
    let a = lower_bound(&src, "A");
    let Kera::Let {
        var: a0,
        value: v0,
        body,
    } = a.as_ref()
    else {
        panic!("the first argument is bound: {}", show(&a))
    };
    assert_eq!(show(v0), "{x}");
    let Kera::Let {
        var: a1,
        value: v1,
        body,
    } = body.as_ref()
    else {
        panic!("the second argument is bound: {}", show(&a))
    };
    assert_eq!(show(v1), "{2}");
    assert_eq!(show(body), format!("{a0} \\cup {a0} \\cup {a1}"));
    assert!(!reads(body, "x"), "the body reads the argument by name");
    assert_eq!(
        show(&lower_bound(&src, "B")),
        "x \\cup x \\cup x + 1",
        "a read and arithmetic over reads are spliced in"
    );
    assert_eq!(
        show(&lower_bound(&src, "C")),
        "x[1] \\cup x[1] \\cup y[\"x\"]",
        "an application of reads is spliced in"
    );
    assert_eq!(
        show(&lower(&src, "A")),
        "{x} \\cup {x} \\cup {2}",
        "without the bindings every argument is spliced in"
    );
}

// ======== `@` in a later update ========

/// `@` in the `k`-th update of `[f EXCEPT !.a = e1, !.b = e2]` is the
/// function after the updates before it, applied at the update's path. It
/// was bound to that function as a term – the updates replayed – so a read
/// of an `@` evaluated them again, and an update reading `@` twice evaluated
/// them twice. With the bindings kept each accumulator is a `LET`, which the
/// first read forces; an `EXCEPT` whose updates read no `@` is the nested
/// form as before, and so is every `EXCEPT` without the bindings.
#[test]
fn an_except_whose_updates_read_at_binds_each_accumulator() {
    let src = module("A == [x EXCEPT !.a = 1, !.b = @ + 1]\nB == [x EXCEPT !.a = 1, !.b = 2]\n");
    let a = lower_bound(&src, "A");
    let Kera::Let {
        var: acc0,
        value: base,
        body,
    } = a.as_ref()
    else {
        panic!("the base is bound: {}", show(&a))
    };
    assert_eq!(show(base), "x");
    let Kera::Let {
        var: acc1,
        value: step,
        body,
    } = body.as_ref()
    else {
        panic!("the first update's result is bound: {}", show(&a))
    };
    assert_eq!(show(step), format!("[{acc0} EXCEPT ![\"a\"] = 1]"));
    assert_eq!(
        show(body),
        format!("[{acc1} EXCEPT ![\"b\"] = {acc1}[\"b\"] + 1]"),
        "`@` reads the accumulator by name"
    );
    assert_eq!(
        show(&lower_bound(&src, "B")),
        "[[x EXCEPT ![\"a\"] = 1] EXCEPT ![\"b\"] = 2]",
        "no `@`: the nested form"
    );
    assert_eq!(
        show(&lower(&src, "A")),
        "[[x EXCEPT ![\"a\"] = 1] EXCEPT ![\"b\"] = [x EXCEPT ![\"a\"] = 1][\"b\"] + 1]",
        "without the bindings `@` is the updates replayed"
    );
}

/// Lower `name` with the terms shared and the actions marked, as the
/// explicit-state engine's lowerer does, and give the term with its marks.
fn lowered_shared(
    src: &str,
    name: &str,
    read: impl FnOnce(&KeraRef, &nixie_tla::lower::ActionMarks<'_>),
) {
    let parsed = parse_file(src).expect("parses");
    let module = parsed.module;
    let mut low = Lowerer::new().with_shared_terms().with_action_names();
    low.add_module(&module);
    let k = low
        .lower_named(&module, name)
        .unwrap_or_else(|e| panic!("lowering {name} failed: {e}"));
    read(&k, &low.take_action_marks(&k));
}

/// Inlining lowers a definition's body at every application of it. Where the
/// terms are shared, an application under values a lowering before bound is
/// taken as that one came to – and a node made again for it, since the
/// explicit-state engine names a step by the mark on a node of the
/// application's own. `Next == Act(1) \/ Act(1) \/ Act(1) \/ Act(2)`: the
/// third `Act(1)` is taken from the first's lowering; each operand is a node
/// of its own, marked as an application of `Act`, and says what its argument
/// says.
#[test]
fn an_action_applied_again_under_the_same_values_is_a_node_of_its_own_with_its_mark() {
    let src = module(
        "Act(n) == x' = x + n /\\ y' = y + n\nNext == Act(1) \\/ Act(1) \\/ Act(1) \\/ Act(2)",
    );
    lowered_shared(&src, "Next", |next, marks| {
        // The disjunctions as written, their operands: nested or not.
        let mut ops: Vec<&KeraRef> = Vec::new();
        let mut stack = vec![next];
        while let Some(t) = stack.pop() {
            match t.as_ref() {
                Kera::Or(xs) => stack.extend(xs.iter().rev()),
                _ => ops.push(t),
            }
        }
        assert_eq!(ops.len(), 4, "{}", show(next));
        for (i, a) in ops.iter().enumerate() {
            for b in &ops[i + 1..] {
                assert!(
                    !std::sync::Arc::ptr_eq(a, b),
                    "each application is a node of its own: {}",
                    show(next)
                );
            }
            let mark = marks
                .get(&std::sync::Arc::as_ptr(a))
                .expect("marked as an application");
            assert!(
                matches!(
                    &mark.inlined,
                    Some(nixie_tla::lower::ActionInlined::Applied { name, .. })
                        if name.as_str() == "Act"
                ),
                "{mark:?}"
            );
        }
        for op in &ops[..3] {
            assert_eq!(show(op), "(x' = x + 1 /\\ y' = y + 1)");
        }
        assert_eq!(show(ops[3]), "(x' = x + 2 /\\ y' = y + 2)");
    });
}

/// An application under other values is no application of the ones before:
/// `F` applied to `1`, to `2` and to `1` again, and to `y` and to `x`.
#[test]
fn an_application_under_other_values_is_lowered_again() {
    let src = module(
        "F(a, b) == <<a + 1, b + 2, a * b>>\n\
         G == <<F(1, 2), F(2, 1), F(1, 2), F(y, x), F(x, y), F(y, x), F(1, 2)>>",
    );
    lowered_shared(&src, "G", |g, _| {
        let Kera::Tuple(items) = g.as_ref() else {
            panic!("a tuple: {}", show(g))
        };
        assert_eq!(items.len(), 7);
        assert_eq!(show(&items[0]), "<<1 + 1, 2 + 2, 1 * 2>>");
        assert_eq!(show(&items[1]), "<<2 + 1, 1 + 2, 2 * 1>>");
        assert_eq!(show(&items[2]), show(&items[0]));
        assert_eq!(show(&items[3]), "<<y + 1, x + 2, y * x>>");
        assert_eq!(show(&items[4]), "<<x + 1, y + 2, x * y>>");
        assert_eq!(show(&items[5]), show(&items[3]));
        assert_eq!(show(&items[6]), show(&items[0]));
    });
}
