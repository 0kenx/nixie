//! `tests`: tests for `model_fmt`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// ======== default_value semantic pins ========
//
// Every expected string below was captured from the pre-conversion
// recursive implementation, so these tests prove the explicit-stack
// conversion is behavior-preserving.

/// Atomic sorts keep their canonical ground defaults.
#[test]
fn test_default_value_atomic_pins() {
    let mut ctx = Context::new();
    let bool_sort = ctx.terms.sorts.bool_sort;
    let int_sort = ctx.terms.sorts.int_sort;
    let real_sort = ctx.terms.sorts.real_sort;
    let string_sort = ctx.terms.sorts.string_sort();
    let bv8 = ctx.terms.sorts.bitvec(8);
    let f32_sort = ctx.terms.sorts.float_sort(8, 24);
    assert_eq!(ctx.default_value(bool_sort), "false");
    assert_eq!(ctx.default_value(int_sort), "0");
    assert_eq!(ctx.default_value(real_sort), "0.0");
    assert_eq!(ctx.default_value(string_sort), "\"\"");
    assert_eq!(ctx.default_value(bv8), "#b00000000");
    assert_eq!(ctx.default_value(f32_sort), "(_ +zero 8 24)");

    let spur = ctx.terms.intern_str("Widget");
    let widget = ctx
        .terms
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(spur));
    assert_eq!(ctx.default_value(widget), "@uc_Widget_0");
}

/// Array defaults are const-arrays over the range default, spelled
/// exactly as before the conversion.
#[test]
fn test_default_value_array_pins() {
    let mut ctx = Context::new();
    let int_sort = ctx.terms.sorts.int_sort;
    let a1 = ctx.terms.sorts.array(int_sort, int_sort);
    let a2 = ctx.terms.sorts.array(int_sort, a1);
    assert_eq!(ctx.default_value(a1), "((as const (Array Int Int)) 0)");
    assert_eq!(
        ctx.default_value(a2),
        "((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0))"
    );
}

/// Well-founded datatype defaults: a compound constructor renders as an
/// application of the field defaults; a nullary constructor renders as
/// its bare name.
#[test]
fn test_default_value_datatype_pins() {
    let mut ctx = Context::new();
    ctx.execute_script("(declare-datatype Pair ((mk-pair (first Int) (second Int))))")
        .expect("datatype declaration script");
    let pair = ctx.terms.sorts.mk_datatype_sort("Pair");
    assert_eq!(ctx.default_value(pair), "(mk-pair 0 0)");

    let mut ctx2 = Context::new();
    ctx2.execute_script("(declare-datatype Color ((red) (green)))")
        .expect("datatype declaration script");
    let color = ctx2.terms.sorts.mk_datatype_sort("Color");
    assert_eq!(ctx2.default_value(color), "red");
}

/// The `(get-model)` infinite-recursion repro: a datatype whose only
/// constructor closes a cycle through an array field,
/// `(declare-datatype T ((c (f (Array Int T)))))`.
///
/// The declaration IS accepted (verified against the working tree), and
/// the sort has no finite ground value, so the default expands the
/// constructor exactly [`DT_DEFAULT_EXPANSION_LIMIT`] times and bottoms
/// out in the honest `?` placeholder.  The original code reset its
/// depth counter to 0 at every re-entry and recursed forever; the
/// budgeted fix produced exactly this value, and the explicit-stack
/// conversion must keep producing it.
#[test]
fn test_default_value_ill_founded_array_cycle_pins() {
    let mut ctx = Context::new();
    ctx.execute_script("(declare-datatype T ((c (f (Array Int T)))))")
        .expect("self-referential array-field datatype is accepted");
    assert!(ctx.terms.sorts.is_datatype_declared("T"));
    let t_sort = ctx.terms.sorts.mk_datatype_sort("T");

    let mut expected = "?".to_string();
    for _ in 0..DT_DEFAULT_EXPANSION_LIMIT {
        expected = format!("(c ((as const (Array Int T)) {expected}))");
    }
    assert_eq!(ctx.default_value(t_sort), expected);
}

/// A *directly* self-referential ill-founded datatype
/// (`(declare-datatype W ((c (f W))))`) also terminates with the honest
/// placeholder at the same budget.
#[test]
fn test_default_value_ill_founded_direct_cycle_terminates() {
    let mut ctx = Context::new();
    ctx.execute_script("(declare-datatype W ((c (f W))))")
        .expect("self-referential datatype is accepted");
    let w_sort = ctx.terms.sorts.mk_datatype_sort("W");

    let mut expected = "?".to_string();
    for _ in 0..DT_DEFAULT_EXPANSION_LIMIT {
        expected = format!("(c {expected})");
    }
    assert_eq!(ctx.default_value(w_sort), expected);
}

/// The full script-level repro from the audit terminates and reports a
/// honest Unknown instead of a placeholder model.
#[test]
fn test_get_model_ill_founded_datatype_script_terminates() {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script(
            "(declare-datatype T ((c (f (Array Int T)))))\n\
                 (declare-const a T)\n\
                 (check-sat)\n\
                 (get-model)",
        )
        .expect("repro script executes");
    assert_eq!(out.first().map(String::as_str), Some("unknown"));
    let model = out.get(1).map(String::as_str).unwrap_or_default();
    assert!(
        model.starts_with("(error"),
        "an incomplete value must not be published: {model}"
    );
}

/// Beyond the removed 512-level cap the walk now renders the true
/// value: the pre-conversion code answered a wrong `?` for every array
/// sort nested deeper than 512.
///
/// Depth is 2000 rather than the usual 50k-100k deep-nesting depth
/// because the *output* of `default_value` is inherently quadratic in
/// array depth – every level embeds its own full sort name – so 100k
/// levels would be a multi-gigabyte string; output construction, not
/// the walk, is the bottleneck.  The walk machinery itself is proven at
/// 12 500 levels on a 128 KiB stack by the `format_sort_name` tests
/// below, which share the same explicit-stack shape with linear output
/// and pin the same ~10 bytes-per-frame threshold a 1 MiB / 100k pair
/// would.  This test's own stack stays at 1 MiB: its depth is 2000, well
/// under the scaling threshold, and nothing here is quadratic in stack.
#[test]
fn test_default_value_deep_array_chain_beyond_old_cap() {
    const DEPTH: usize = 2000;
    // STACK-1MIB: deliberately 1 MiB, not swept to 128 KiB – depth is
    // 2000 (sub-10,000), well under the scaling threshold and nothing
    // here is quadratic in stack.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut ctx = Context::new();
            let int_sort = ctx.terms.sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..DEPTH {
                sort = ctx.terms.sorts.array(int_sort, sort);
            }
            let value = ctx.default_value(sort);
            assert!(
                !value.contains('?'),
                "a finite array sort must never render the `?` placeholder"
            );
            assert_eq!(value.matches("((as const ").count(), DEPTH);
            assert!(value.starts_with("((as const (Array Int "));
            // The innermost value is the Int default `0` wrapped by one
            // closing paren per level.
            let expected_suffix = format!(" 0{}", ")".repeat(DEPTH));
            assert!(
                value.ends_with(&expected_suffix),
                "value must bottom out in the Int default"
            );
        })
        .expect("spawn deep default-value thread");
    handle.join().expect("deep default-value must not overflow");
}

// ======== format_sort_name ========

/// Leaf and compound sort names, pinned against the pre-conversion
/// recursive renderer.
#[test]
fn test_format_sort_name_pins() {
    let mut ctx = Context::new();
    let int_sort = ctx.terms.sorts.int_sort;
    let bool_sort = ctx.terms.sorts.bool_sort;
    let bv8 = ctx.terms.sorts.bitvec(8);
    let f32_sort = ctx.terms.sorts.float_sort(8, 24);
    let arr = ctx.terms.sorts.array(int_sort, bv8);
    let nested = ctx.terms.sorts.array(arr, bool_sort);
    assert_eq!(ctx.format_sort_name(int_sort), "Int");
    assert_eq!(ctx.format_sort_name(bv8), "(_ BitVec 8)");
    assert_eq!(ctx.format_sort_name(f32_sort), "(_ FloatingPoint 8 24)");
    assert_eq!(ctx.format_sort_name(arr), "(Array Int (_ BitVec 8))");
    assert_eq!(
        ctx.format_sort_name(nested),
        "(Array (Array Int (_ BitVec 8)) Bool)"
    );

    ctx.execute_script("(declare-datatype Pair ((mk-pair (first Int) (second Int))))")
        .expect("datatype declaration script");
    let pair = ctx.terms.sorts.mk_datatype_sort("Pair");
    assert_eq!(ctx.format_sort_name(pair), "Pair");
}

/// Deep-nesting regression: a 12 500-level range-nested array sort (built
/// through the builder API in O(1) stack) renders on a 128 KiB thread
/// stack.  The pre-conversion renderer recursed natively per level, so
/// returning at all is the proof; the exact length pins correctness
/// (`len("(Array Int ") + len(")") = 12` added bytes per level).
#[test]
fn test_format_sort_name_deep_range_chain_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 12_500;
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut ctx = Context::new();
            let int_sort = ctx.terms.sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..DEPTH {
                sort = ctx.terms.sorts.array(int_sort, sort);
            }
            let name = ctx.format_sort_name(sort);
            assert_eq!(name.len(), 12 * DEPTH + 3);
            assert!(name.starts_with("(Array Int (Array Int "));
            // The innermost sort is `Int`, closed by one paren per level.
            let suffix = format!("Int{}", ")".repeat(DEPTH));
            assert!(name.ends_with(&suffix));
        })
        .expect("spawn deep-format thread");
    handle.join().expect("deep-format thread must not overflow");
}

/// Same regression with the nesting on the domain side, which exercises
/// the domain-first descent frames.
#[test]
fn test_format_sort_name_deep_domain_chain_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 12_500;
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut ctx = Context::new();
            let int_sort = ctx.terms.sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..DEPTH {
                sort = ctx.terms.sorts.array(sort, int_sort);
            }
            let name = ctx.format_sort_name(sort);
            assert_eq!(name.len(), 12 * DEPTH + 3);
            assert!(name.starts_with("(Array (Array "));
            assert!(name.ends_with(" Int) Int)"));
        })
        .expect("spawn deep-format thread");
    handle.join().expect("deep-format thread must not overflow");
}

/// Shared-DAG regression for the memo: a doubling array sort
/// (`s[i+1] = (Array s[i] s[i])`) is rendered once per *distinct* sort,
/// not once per path.
///
/// Depth is 20 rather than the usual 50-60 doubling levels because the
/// *output* is inherently exponential in doubling depth – SMT-LIB sort
/// syntax has no sharing, so the rendered text of level `n` has length
/// `12 * 2^n - 9` and 60 levels would be an exabyte-scale string no
/// algorithm could materialize.  At depth 20 the test pins the exact
/// (12.6 MB) length and must complete quickly.
#[test]
fn test_format_sort_name_shared_doubling_dag() {
    const LEVELS: u32 = 20;
    let mut ctx = Context::new();
    let int_sort = ctx.terms.sorts.int_sort;
    let mut sort = int_sort;
    for _ in 0..LEVELS {
        sort = ctx.terms.sorts.array(sort, sort);
    }
    let name = ctx.format_sort_name(sort);
    // len(n) = 2 * len(n-1) + len("(Array ") + len(" ") + len(")")
    //        = 2 * len(n-1) + 9, len(0) = 3  =>  len(n) = 12 * 2^n - 9.
    let expected_len = 12usize * (1usize << LEVELS) - 9;
    assert_eq!(name.len(), expected_len);
    assert!(name.starts_with("(Array (Array "));
}

// ======== get_model through the public surface ========

/// An unconstrained array constant round-trips its sort and default
/// value through `(get-model)` exactly as before the conversion.
#[test]
fn test_get_model_array_const_roundtrip() {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script("(declare-const a (Array Int Int))\n(check-sat)\n(get-model)")
        .expect("valid script executes");
    let model = out.last().map(String::as_str).unwrap_or_default();
    assert!(
        model.contains("(define-fun a () (Array Int Int) "),
        "model must render the array sort name: {model}"
    );
}

// ======== parameter / parametric sort names ========

/// A sort *parameter* renders as its declared name. It used to render as
/// the literal string "Unknown", so every parameter of every definition
/// printed identically.
#[test]
fn test_format_sort_name_parameter_uses_its_real_name() {
    let mut ctx = Context::new();
    let t_param = ctx.terms.sorts.mk_sort_parameter("T");
    let u_param = ctx.terms.sorts.mk_sort_parameter("U");

    assert_eq!(ctx.format_sort_name(t_param), "T");
    assert_eq!(ctx.format_sort_name(u_param), "U");
    assert_ne!(
        ctx.format_sort_name(t_param),
        ctx.format_sort_name(u_param),
        "two distinct parameters must not collapse onto one printed name"
    );
}

/// A parametric application renders as `(Name arg...)`, exactly as
/// `SmtLibPrinter::write_sort` spells it, with the head name resolved
/// through the *sort* manager's interner.
#[test]
fn test_format_sort_name_parametric_instance_uses_its_real_name() {
    let mut ctx = Context::new();
    let int_sort = ctx.terms.sorts.int_sort;
    let bool_sort = ctx.terms.sorts.bool_sort;
    ctx.terms.sorts.declare_parametric_sort("List", 1);
    ctx.terms.sorts.declare_parametric_sort("Pair", 2);

    let list_int = ctx
        .terms
        .sorts
        .instantiate_parametric_sort("List", &[int_sort])
        .expect("List has arity 1");
    let pair = ctx
        .terms
        .sorts
        .instantiate_parametric_sort("Pair", &[list_int, bool_sort])
        .expect("Pair has arity 2");

    assert_eq!(ctx.format_sort_name(list_int), "(List Int)");
    assert_eq!(ctx.format_sort_name(pair), "(Pair (List Int) Bool)");
}

/// The parametric arguments are walked on the same explicit heap stack as
/// array domains, so a deeply nested application does not touch the
/// native stack: `(List (List ... Int ...))`.
#[test]
fn test_format_sort_name_deeply_nested_parametric() {
    // Stack and depth scale together (1 MiB/20k -> 128 KiB/2.5k): the
    // ~52 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 2_500;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut ctx = Context::new();
            let int_sort = ctx.terms.sorts.int_sort;
            ctx.terms.sorts.declare_parametric_sort("List", 1);
            let mut sort = int_sort;
            for _ in 0..DEPTH {
                sort = ctx
                    .terms
                    .sorts
                    .instantiate_parametric_sort("List", &[sort])
                    .expect("List has arity 1");
            }
            let name = ctx.format_sort_name(sort);
            // "(List " * DEPTH + "Int" + ")" * DEPTH
            assert_eq!(name.len(), 7 * DEPTH + 3);
            assert!(name.starts_with("(List (List "));
            // The innermost `Int` is followed by one closing paren per
            // level: `(List (List ... (List Int)...))`.
            assert!(name.ends_with(&format!(" Int{}", ")".repeat(DEPTH))));
        })
        .expect("spawn deep-parametric thread");
    handle
        .join()
        .expect("deep-parametric thread must not overflow");
}

/// End to end through `get_model`: constants declared at a parametric
/// instance and at a sort parameter report their real sort names.  Both
/// used to report the single name "Unknown", so a model could not even
/// tell the two constants' sorts apart.
///
/// Declared through the `Context` API rather than a script because the
/// SMT-LIB front end does not yet accept an applied user sort
/// constructor in sort position (`parse_sort` handles only `Array`
/// there); the model formatter is what is under test here either way.
#[test]
fn test_get_model_parameter_and_parametric_sorts_show_real_names() {
    let mut ctx = Context::new();
    let int_sort = ctx.terms.sorts.int_sort;
    ctx.terms.sorts.declare_parametric_sort("List", 1);
    let list_int = ctx
        .terms
        .sorts
        .instantiate_parametric_sort("List", &[int_sort])
        .expect("List has arity 1");
    let t_param = ctx.terms.sorts.mk_sort_parameter("T");

    ctx.declare_const("xs", list_int);
    ctx.declare_const("t", t_param);
    assert_eq!(ctx.check_sat(), SolverResult::Sat);

    let model = ctx.get_model().expect("sat check produces a model");
    let sorts: crate::prelude::HashMap<&str, &str> = model
        .iter()
        .map(|(name, sort, _)| (name.as_str(), sort.as_str()))
        .collect();
    assert_eq!(sorts.get("xs").copied(), Some("(List Int)"));
    assert_eq!(sorts.get("t").copied(), Some("T"));
}
