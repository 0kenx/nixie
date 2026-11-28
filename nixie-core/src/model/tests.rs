//! `tests`: tests for `model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_value_bool() {
    let v = Value::Bool(true);
    assert!(v.is_bool());
    assert_eq!(v.as_bool(), Some(true));
    assert_eq!(format!("{}", v), "true");
}

#[test]
fn test_value_int() {
    let v = Value::Int(42);
    assert!(v.is_int());
    assert_eq!(v.as_int(), Some(42));
    assert_eq!(format!("{}", v), "42");
}

#[test]
fn test_value_rational() {
    let v = Value::Rational(Rational64::new(1, 2));
    assert!(v.is_rational());
    assert_eq!(v.as_rational(), Some(Rational64::new(1, 2)));
    assert_eq!(format!("{}", v), "(/ 1 2)");
}

#[test]
fn test_value_bitvec() {
    let v = Value::BitVec(8, 255);
    assert!(v.is_bitvec());
    assert_eq!(v.as_bitvec(), Some((8, 255)));
    assert_eq!(format!("{}", v), "#b11111111");
}

/// A string value's `Display` is SMT-LIB *source text*, so it must carry
/// the same escapes the printers emit – it used to carry none at all,
/// which turned any value containing a quote into unreadable output.
#[test]
fn test_value_string_display_is_a_wellformed_literal() {
    for (value, expected) in [
        ("", r#""""#),
        ("hello world", r#""hello world""#),
        ("a\"b", r#""a""b""#),
        ("a\\b", r#""a\b""#),
        ("\\u0041", r#""\u{5c}u0041""#),
        ("\u{e9}", r#""\u{e9}""#),
        ("\u{0}", r#""\u{0}""#),
        ("\u{2ffff}", r#""\u{2ffff}""#),
    ] {
        let v = Value::String(value.to_string());
        assert_eq!(v.as_string(), Some(value));
        assert_eq!(format!("{v}"), expected, "{value:?} displayed wrongly");
    }
}

#[test]
fn test_model_basic() {
    let mut model = Model::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);

    model.assign(t1, Value::Bool(true));
    model.assign(t2, Value::Int(42));

    assert_eq!(model.len(), 2);
    assert!(model.has(t1));
    assert!(model.has(t2));
    assert_eq!(model.get(t1), Some(&Value::Bool(true)));
    assert_eq!(model.get(t2), Some(&Value::Int(42)));
}

#[test]
fn test_model_remove() {
    let mut model = Model::new();
    let t1 = TermId::from(1u32);

    model.assign(t1, Value::Bool(true));
    assert!(model.has(t1));

    model.remove(t1);
    assert!(!model.has(t1));
}

#[test]
fn test_model_merge() {
    let mut m1 = Model::new();
    let mut m2 = Model::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    let t3 = TermId::from(3u32);

    m1.assign(t1, Value::Bool(true));
    m1.assign(t2, Value::Int(42));

    m2.assign(t2, Value::Int(100)); // Should not override
    m2.assign(t3, Value::Bool(false));

    m1.merge(&m2);

    assert_eq!(m1.len(), 3);
    assert_eq!(m1.get(t1), Some(&Value::Bool(true)));
    assert_eq!(m1.get(t2), Some(&Value::Int(42))); // Original preserved
    assert_eq!(m1.get(t3), Some(&Value::Bool(false)));
}

/// `Value::default_for_sort` unrolls nested array sorts with a loop.
/// `None` means "cannot default this sort", not an error channel, so a
/// depth cap could only ever return a wrong default; recursing aborted
/// the process instead. `SortManager::array` is `pub` and interns in
/// constant stack, so an embedder can reach any depth.
///
/// Runs on a 128 KiB stack; the assertion is that the call returns.
#[test]
fn test_default_for_sort_survives_a_deeply_nested_array_sort() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut sorts = SortManager::new();
            let int_sort = sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..12_500 {
                sort = sorts.array(int_sort, sort);
            }
            let value = Value::default_for_sort(sort, &sorts);
            let mut levels = 0usize;
            let mut node = value.as_ref();
            while let Some(Value::Array(default, _)) = node {
                levels += 1;
                node = Some(default.as_ref());
            }
            (levels, matches!(node, Some(Value::Int(0))))
        })
        .expect("spawn");
    let (levels, innermost_is_int_zero) = handle.join().expect("worker thread must not overflow");
    assert_eq!(levels, 12_500);
    assert!(innermost_is_int_zero);
}

#[test]
fn test_value_default_for_sort() {
    let manager = crate::sort::SortManager::new();
    assert_eq!(
        Value::default_for_sort(manager.bool_sort, &manager),
        Some(Value::Bool(false))
    );
    assert_eq!(
        Value::default_for_sort(manager.int_sort, &manager),
        Some(Value::Int(0))
    );
}

/// Regression test mirroring
/// `factory::tests::test_default_value_dispatches_on_sort_kind_not_raw_sort_id`:
/// `default_for_sort` used to hardcode `sort.0 == 3 => ...`-style raw-id
/// checks too (it had no `String`/`BitVec`/`Array` arms at all, so
/// anything past `Real` silently fell through to `Undefined`). A BitVec
/// sort landing on a non-built-in raw id must get a same-width zero
/// BitVec, not `Undefined`.
#[test]
fn test_value_default_for_sort_dispatches_on_sort_kind() {
    let mut manager = crate::sort::SortManager::new();
    let bv16 = manager.bitvec(16);
    assert_eq!(
        Value::default_for_sort(bv16, &manager),
        Some(Value::BitVec(16, 0))
    );

    let arr = manager.array(manager.int_sort, manager.bool_sort);
    assert_eq!(
        Value::default_for_sort(arr, &manager),
        Some(Value::Array(Box::new(Value::Bool(false)), Vec::new()))
    );

    // A sort this associated function genuinely cannot default (no
    // per-sort counter to mint a fresh, sound uninterpreted element).
    let spur = manager.intern_str("S");
    let uninterpreted = manager.intern(crate::sort::SortKind::Uninterpreted(spur));
    assert_eq!(Value::default_for_sort(uninterpreted, &manager), None);

    // A `SortId` unknown to `manager` at all.
    assert_eq!(Value::default_for_sort(SortId(9_999), &manager), None);
}

// ======== FuncInterp ========

#[test]
fn test_func_interp_new_empty() {
    let fi = FuncInterp::new(2, Value::Int(0));
    assert_eq!(fi.num_entries(), 0);
    assert_eq!(fi.arity, 2);
    assert_eq!(fi.else_value, Value::Int(0));
}

#[test]
fn test_func_interp_add_entry_and_evaluate() {
    let mut fi = FuncInterp::new(1, Value::Int(-1));
    fi.add_entry(vec![Value::Int(0)], Value::Int(42));
    // Exact match
    assert_eq!(fi.evaluate(&[Value::Int(0)]), &Value::Int(42));
    // No match → else_value
    assert_eq!(fi.evaluate(&[Value::Int(99)]), &Value::Int(-1));
}

#[test]
fn test_func_interp_evaluate_first_match_wins() {
    let mut fi = FuncInterp::new(1, Value::Int(0));
    fi.add_entry(vec![Value::Int(1)], Value::Int(10));
    fi.add_entry(vec![Value::Int(1)], Value::Int(20)); // duplicate key; first wins
    assert_eq!(fi.evaluate(&[Value::Int(1)]), &Value::Int(10));
}

#[test]
fn test_func_interp_multi_arg() {
    let mut fi = FuncInterp::new(2, Value::Bool(false));
    fi.add_entry(vec![Value::Int(3), Value::Int(4)], Value::Bool(true));
    assert_eq!(
        fi.evaluate(&[Value::Int(3), Value::Int(4)]),
        &Value::Bool(true)
    );
    assert_eq!(
        fi.evaluate(&[Value::Int(3), Value::Int(5)]),
        &Value::Bool(false)
    );
}

// ======== Model::add_func_interp / get_func_interp ========

#[test]
fn test_model_add_and_get_func_interp() {
    let mut model = Model::new();
    let mut rodeo =
        crate::interner::Rodeo::with_hasher(crate::interner::FxBuildHasherDbg::default());
    let f = rodeo.get_or_intern("f");

    let mut fi = FuncInterp::new(1, Value::Int(0));
    fi.add_entry(vec![Value::Int(7)], Value::Int(49));
    model.add_func_interp(f, fi);

    let retrieved = model.get_func_interp(f);
    assert!(retrieved.is_some());
    let fi2 = retrieved.unwrap();
    assert_eq!(fi2.num_entries(), 1);
    assert_eq!(fi2.evaluate(&[Value::Int(7)]), &Value::Int(49));
    assert_eq!(fi2.evaluate(&[Value::Int(0)]), &Value::Int(0));
}

#[test]
fn test_model_get_func_interp_missing_returns_none() {
    let model = Model::new();
    let mut rodeo =
        crate::interner::Rodeo::with_hasher(crate::interner::FxBuildHasherDbg::default());
    let g = rodeo.get_or_intern("g");
    assert!(model.get_func_interp(g).is_none());
}

// ======== Deeply nested values ========
//
// Regression tests for: "`Value` recurses structurally, so a deep value
// aborts the process". Every case builds its value with an *iterative*
// loop – a recursive helper would overflow before the assertion ran – and
// runs on a thread with an explicitly small (1 MiB) stack, the size an
// embedder's worker thread typically gets. A stack overflow aborts the
// whole process rather than failing a test, so "the case returned at all"
// *is* the assertion; the value checks on top of that make sure the
// iterative implementations still compute the right answer.
//
// Before these traits were written by hand, the derived versions aborted
// on this shape somewhere between 20 000 and 40 000 levels.

/// Stack size every deep case runs under.
const SMALL_STACK: usize = 1 << 17;

/// A depth well past anything a native-stack recursion could survive.
const DEEP: usize = 25_000;

/// Run `body` on a thread with a deliberately small stack.
///
/// A stack overflow inside `body` aborts the process rather than
/// unwinding, so this helper cannot turn one into a test failure – that
/// is the point. The test run itself fails, loudly.
fn on_small_stack<T, F>(body: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("spawn small-stack thread")
        .join()
        .expect("small-stack thread panicked")
}

/// `Array(Array(... Array(leaf) ...))`, `depth` levels of it, nested
/// through the default-element slot and built without recursion.
fn deep_array(depth: usize, leaf: Value) -> Value {
    let mut value = leaf;
    for _ in 0..depth {
        value = Value::Array(Box::new(value), Vec::new());
    }
    value
}

/// The same shape nested through an *exception value* instead, which is
/// what a `store` chain in value position produces.
fn deep_store_chain(depth: usize, leaf: Value) -> Value {
    let mut value = leaf;
    for i in 0..depth {
        value = Value::Array(
            Box::new(Value::Int(-1)),
            vec![(Value::Int(i as i64), value)],
        );
    }
    value
}

/// How many `Array`/`Datatype` levels deep `value` nests, counted with an
/// explicit worklist.
fn nesting_depth(value: &Value) -> usize {
    let mut deepest = 0usize;
    let mut work = vec![(value, 0usize)];
    while let Some((node, level)) = work.pop() {
        deepest = deepest.max(level);
        match node {
            Value::Array(default, excs) => {
                work.push((default, level + 1));
                for (key, item) in excs {
                    work.push((key, level + 1));
                    work.push((item, level + 1));
                }
            }
            Value::Datatype(_, args) => {
                for arg in args {
                    work.push((arg, level + 1));
                }
            }
            _ => {}
        }
    }
    deepest
}

#[test]
fn test_deep_value_drops_on_a_small_stack() {
    // The value must be *dropped inside* the small-stack thread for this
    // to mean anything: the drop glue is what recursed.
    let depth = on_small_stack(|| {
        let value = deep_array(DEEP, Value::Int(7));
        let depth = nesting_depth(&value);
        drop(value);
        depth
    });
    assert_eq!(depth, DEEP);
}

#[test]
fn test_deep_store_shaped_value_drops_on_a_small_stack() {
    let depth = on_small_stack(|| {
        let value = deep_store_chain(DEEP, Value::Int(7));
        let depth = nesting_depth(&value);
        drop(value);
        depth
    });
    assert_eq!(depth, DEEP);
}

#[test]
fn test_deep_value_clones_on_a_small_stack() {
    let (equal, depth) = on_small_stack(|| {
        let value = deep_store_chain(DEEP, Value::String("leaf".to_string()));
        let copy = value.clone();
        // Both the original and the clone are dropped here, on the small
        // stack, after being compared.
        (copy == value, nesting_depth(&copy))
    });
    assert!(
        equal,
        "the iterative clone must reproduce the value exactly"
    );
    assert_eq!(depth, DEEP);
}

#[test]
fn test_deep_value_compares_on_a_small_stack() {
    let (same, differs) = on_small_stack(|| {
        let a = deep_array(DEEP, Value::Int(1));
        let b = deep_array(DEEP, Value::Int(1));
        let c = deep_array(DEEP, Value::Int(2));
        (a == b, a != c)
    });
    assert!(same, "identical deep values must compare equal");
    assert!(differs, "a differing leaf must still be detected");
}

#[test]
fn test_deep_value_formats_on_a_small_stack() {
    let (display, debug) = on_small_stack(|| {
        let value = deep_array(DEEP, Value::Int(7));
        (format!("{value}"), format!("{value:?}"))
    });
    // `Display` unrolls the default chain: `depth` opening prefixes, the
    // leaf, then `depth` closing parens.
    let (prefix, suffix) = display.split_once('7').expect("the leaf is printed");
    assert_eq!(prefix.matches("((as const) ").count(), DEEP);
    assert_eq!(suffix, ")".repeat(DEEP));
    assert_eq!(debug.matches("Array(").count(), DEEP);
    assert!(debug.contains("Int(7)"));
}

#[test]
fn test_value_formatting_matches_the_derived_shapes() {
    // The hand-written `Debug` has to render exactly what the derive did,
    // and `Display` exactly what the recursive version did.
    let leaf = Value::Array(Box::new(Value::Int(0)), Vec::new());
    assert_eq!(format!("{leaf:?}"), "Array(Int(0), [])");
    assert_eq!(format!("{leaf}"), "((as const) 0)");

    let stored = Value::Array(
        Box::new(Value::Int(0)),
        vec![
            (Value::Int(1), Value::Bool(true)),
            (Value::String("k".to_string()), Value::Undefined),
        ],
    );
    assert_eq!(
        format!("{stored:?}"),
        "Array(Int(0), [(Int(1), Bool(true)), (String(\"k\"), Undefined)])"
    );
    assert_eq!(format!("{stored}"), "(store ... 0)");

    let dt = Value::Datatype(3, vec![Value::Int(1), Value::Bool(false)]);
    assert_eq!(format!("{dt:?}"), "Datatype(3, [Int(1), Bool(false)])");
    assert_eq!(format!("{dt}"), "(C3 ...)");
    assert_eq!(
        format!("{:?}", Value::Datatype(4, Vec::new())),
        "Datatype(4, [])"
    );
    assert_eq!(format!("{:?}", Value::BitVec(8, 255)), "BitVec(8, 255)");
    assert_eq!(format!("{:?}", Value::Undefined), "Undefined");
    assert_eq!(
        format!("{:?}", Value::FloatingPoint(true, 1, 2)),
        "FloatingPoint(true, 1, 2)"
    );
}

#[test]
fn test_value_clone_and_eq_preserve_nested_structure() {
    let value = Value::Array(
        Box::new(Value::Datatype(1, vec![Value::Int(5)])),
        vec![(
            Value::Int(2),
            Value::Array(Box::new(Value::Bool(true)), Vec::new()),
        )],
    );
    let copy = value.clone();
    assert_eq!(copy, value);
    assert_eq!(format!("{copy:?}"), format!("{value:?}"));

    // Mismatches at every structural position must still be detected.
    let other_default = Value::Array(
        Box::new(Value::Datatype(1, vec![Value::Int(6)])),
        vec![(
            Value::Int(2),
            Value::Array(Box::new(Value::Bool(true)), Vec::new()),
        )],
    );
    assert_ne!(other_default, value);
    let other_key = Value::Array(
        Box::new(Value::Datatype(1, vec![Value::Int(5)])),
        vec![(
            Value::Int(3),
            Value::Array(Box::new(Value::Bool(true)), Vec::new()),
        )],
    );
    assert_ne!(other_key, value);
    let shorter = Value::Array(
        Box::new(Value::Datatype(1, vec![Value::Int(5)])),
        Vec::new(),
    );
    assert_ne!(shorter, value);
    assert_ne!(
        Value::Datatype(1, Vec::new()),
        Value::Datatype(2, Vec::new())
    );
}

// ======== Int / Real value-shape bridge ========

#[test]
fn test_value_eq_bridges_int_and_integral_rational() {
    // The evaluator produces both shapes for the same Real number, so
    // they must compare equal; a non-integral rational must not.
    assert_eq!(Value::Int(1), Value::Rational(Rational64::from_integer(1)));
    assert_eq!(
        Value::Rational(Rational64::from_integer(-4)),
        Value::Int(-4)
    );
    assert_ne!(Value::Int(1), Value::Rational(Rational64::new(1, 2)));
    assert_ne!(Value::Int(2), Value::Rational(Rational64::from_integer(1)));
    assert_ne!(Value::Int(1), Value::Bool(true));
}

#[test]
fn test_func_interp_evaluate_bridges_int_and_integral_rational() {
    // `FuncInterp::evaluate` matches its argument table with `==`, so it
    // inherits the bridge: an entry keyed on a Real literal's value is
    // found by a numerically equal computed argument.
    let mut fi = FuncInterp::new(1, Value::Int(0));
    fi.add_entry(
        vec![Value::Rational(Rational64::from_integer(3))],
        Value::Int(9),
    );
    assert_eq!(fi.evaluate(&[Value::Int(3)]), &Value::Int(9));
    assert_eq!(
        fi.evaluate(&[Value::Rational(Rational64::new(7, 2))]),
        &Value::Int(0)
    );
}

#[test]
fn test_model_merge_preserves_func_interps() {
    let mut m1 = Model::new();
    let mut m2 = Model::new();
    let mut rodeo =
        crate::interner::Rodeo::with_hasher(crate::interner::FxBuildHasherDbg::default());
    let f1 = rodeo.get_or_intern("f1");
    let f2 = rodeo.get_or_intern("f2");

    let fi1 = FuncInterp::new(0, Value::Int(1));
    let fi2 = FuncInterp::new(0, Value::Int(2));
    m1.add_func_interp(f1, fi1);
    m2.add_func_interp(f2, fi2);

    m1.merge(&m2);
    assert!(m1.get_func_interp(f1).is_some());
    assert!(m1.get_func_interp(f2).is_some());
}
