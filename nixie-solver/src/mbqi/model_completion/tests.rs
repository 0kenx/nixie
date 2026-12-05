//! `tests`: tests for `model_completion`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::interner::Key;

/// Run `f` on a dedicated 128 KiB stack: overflow aborts the process, so
/// returning at all is part of the assertion.
///
/// This stack and every depth below were scaled down together by a factor
/// of 8 (from 1 MiB / 100 000).  The pin is the ~10 bytes of stack per
/// nesting level, not the absolute depth, and the smaller pair keeps the
/// interned terms out of swap.  Never raise one without the other.
fn run_on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

/// Pin `eval_to_const`'s outputs so the explicit-stack conversion is
/// proven behavior-preserving, including the deliberately preserved
/// quirks (mixed Int/Real `Add` folds to `None`).
#[test]
fn eval_to_const_pins_semantics() {
    let mut m = TermManager::new();
    let five = m.mk_int(5);
    assert_eq!(ModelCompleter::eval_to_const(five, &mut m), Some(five));

    let neg_five = m.mk_neg(five);
    let minus_five = m.mk_int(-5);
    assert_eq!(
        ModelCompleter::eval_to_const(neg_five, &mut m),
        Some(minus_five)
    );

    let neg_neg_five = m.mk_neg(neg_five);
    assert_eq!(
        ModelCompleter::eval_to_const(neg_neg_five, &mut m),
        Some(five)
    );

    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let three = m.mk_int(3);
    let sum = m.mk_add([one, two, three]);
    let six = m.mk_int(6);
    assert_eq!(ModelCompleter::eval_to_const(sum, &mut m), Some(six));

    let half = m.mk_real(Rational64::new(1, 2));
    let three_halves = m.mk_real(Rational64::new(3, 2));
    let real_sum = m.mk_add([half, three_halves]);
    let expected = m.mk_real(Rational64::from_integer(2));
    assert_eq!(
        ModelCompleter::eval_to_const(real_sum, &mut m),
        Some(expected)
    );

    // Mixed Int/Real Add is not folded (both all_int and all_real drop).
    let mixed = m.mk_add([one, half]);
    assert_eq!(ModelCompleter::eval_to_const(mixed, &mut m), None);

    let x = m.mk_var("x", m.sorts.int_sort);
    let with_var = m.mk_add([one, x]);
    assert_eq!(ModelCompleter::eval_to_const(with_var, &mut m), None);

    let ten = m.mk_int(10);
    let diff = m.mk_sub(ten, three);
    let seven = m.mk_int(7);
    assert_eq!(ModelCompleter::eval_to_const(diff, &mut m), Some(seven));

    // Mixed-sort Sub is not folded.
    let mixed_sub = m.mk_sub(ten, half);
    assert_eq!(ModelCompleter::eval_to_const(mixed_sub, &mut m), None);

    assert_eq!(ModelCompleter::eval_to_const(x, &mut m), None);
}

/// `eval_to_const` folds through the constructors, so it is exact past
/// `i64`. Its `Rational64` accumulators used to add, subtract and negate
/// unchecked – `(+ i64::MAX i64::MAX)` panicked a checked build (every
/// `Int` operand went into a `Rational64` side sum, used or not) and a
/// `Real` sum past the range wrapped in a release one, here in the code
/// that writes candidate model values. The nodes are built raw: the
/// constructors would fold them before this evaluator ever saw them.
#[test]
fn eval_to_const_is_exact_past_i64() {
    let mut m = TermManager::new();
    let (int, real) = (m.sorts.int_sort, m.sorts.real_sort);
    let (max, min) = (m.mk_int(i64::MAX), m.mk_int(i64::MIN));
    let sum = m.intern_term(TermKind::Add(smallvec::smallvec![max, max]), int);
    assert_eq!(
        ModelCompleter::eval_to_const(sum, &mut m),
        Some(m.mk_int(BigInt::from(i64::MAX) * 2))
    );
    let diff = m.intern_term(TermKind::Sub(min, max), int);
    assert_eq!(
        ModelCompleter::eval_to_const(diff, &mut m),
        Some(m.mk_int(BigInt::from(i64::MIN) - BigInt::from(i64::MAX)))
    );
    let neg = m.intern_term(TermKind::Neg(min), int);
    assert_eq!(
        ModelCompleter::eval_to_const(neg, &mut m),
        Some(m.mk_int(BigInt::from(1i128 << 63)))
    );
    // A Real sum the `Rational64` of a `RealConst` cannot hold is not a
    // constant (it used to wrap); one it can, is.
    let wide = m.mk_real(Rational64::new(4611686018427387904, 1));
    let real_sum = m.intern_term(TermKind::Add(smallvec::smallvec![wide, wide]), real);
    assert_eq!(ModelCompleter::eval_to_const(real_sum, &mut m), None);
    let fits = m.mk_real(Rational64::new(i64::MAX, 2));
    let real_sum = m.intern_term(TermKind::Add(smallvec::smallvec![fits, fits]), real);
    assert_eq!(
        ModelCompleter::eval_to_const(real_sum, &mut m),
        Some(m.mk_real(Rational64::new(i64::MAX, 1)))
    );
    let real_diff = m.intern_term(TermKind::Sub(min, wide), real);
    assert_eq!(ModelCompleter::eval_to_const(real_diff, &mut m), None);
}

/// A 12 500-deep Sub chain must evaluate on a 128 KiB stack (the retired
/// recursion overflowed), both when it folds to a constant and when it
/// short-circuits on a variable leaf.
#[test]
fn eval_to_const_survives_deep_chains_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let one = m.mk_int(1);

        let mut chain = m.mk_int(0);
        for _ in 0..DEPTH {
            chain = m.mk_sub(chain, one);
        }
        let expected = m.mk_int(-(DEPTH as i64));
        assert_eq!(ModelCompleter::eval_to_const(chain, &mut m), Some(expected));

        let x = m.mk_var("x", m.sorts.int_sort);
        let mut var_chain = x;
        for _ in 0..DEPTH {
            var_chain = m.mk_sub(var_chain, one);
        }
        assert_eq!(ModelCompleter::eval_to_const(var_chain, &mut m), None);
    });
}

/// A doubling `Add` DAG is exponential without the memo (the retired
/// recursion re-evaluated both shared operands at every level); with the
/// memo it must fold essentially instantly, to the exact value.
#[test]
fn eval_to_const_memoizes_shared_dags() {
    const LEVELS: usize = 55;
    let mut m = TermManager::new();
    let mut term = m.mk_int(1);
    for _ in 0..LEVELS {
        term = m.mk_add([term, term]);
    }
    let expected = m.mk_int(num_bigint::BigInt::from(1u64) << LEVELS);
    assert_eq!(ModelCompleter::eval_to_const(term, &mut m), Some(expected));
}

/// `MacroSolver::contains_function` must walk a 12 500-deep term on a
/// 128 KiB stack; the "absent" answer requires visiting every node.
#[test]
fn contains_function_survives_deep_terms_on_a_tiny_stack() {
    const DEPTH: usize = 12_500;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let mut chain = x;
        for _ in 0..DEPTH {
            chain = m.mk_apply("f", [chain], int_sort);
        }
        let f = m.intern_str("f");
        let g = m.intern_str("g");
        let solver = MacroSolver::new();
        assert!(solver.contains_function(chain, f, &m));
        assert!(!solver.contains_function(chain, g, &m));
    });
}

/// `ModelFixer::collect_partial_functions` must survive a 12 500-deep
/// quantifier body on a 128 KiB stack, and its new visited set must make
/// a doubling DAG linear (the retired recursion had no visited set at
/// all).  `LEVELS` is a doubling count, not a stack depth, so it does not
/// scale with the thread stack.
#[test]
fn collect_partial_functions_survives_depth_and_shared_dags() {
    const DEPTH: usize = 12_500;
    const LEVELS: usize = 55;
    run_on_small_stack(|| {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", int_sort);
        let p_x = m.mk_apply("P", [x], bool_sort);

        let mut chain = p_x;
        for _ in 0..DEPTH {
            chain = m.mk_apply("f", [chain], bool_sort);
        }
        let qf = QuantifiedFormula::new(TermId::new(1), SmallVec::new(), chain, true);
        let fixer = ModelFixer::new();
        let p = m.intern_str("P");
        let functions = fixer.collect_partial_functions(core::slice::from_ref(&qf), &m);
        assert_eq!(functions.len(), 1, "only P is applied to a variable");
        assert!(functions.contains(&p));

        // Doubling DAG: exponential without the visited set.
        let mut dag = p_x;
        for _ in 0..LEVELS {
            dag = m.mk_apply("g", [dag, dag], bool_sort);
        }
        let qf = QuantifiedFormula::new(TermId::new(2), SmallVec::new(), dag, true);
        let functions = fixer.collect_partial_functions(core::slice::from_ref(&qf), &m);
        assert_eq!(functions.len(), 1);
        assert!(functions.contains(&p));
    });
}

#[test]
fn test_completed_model_creation() {
    let model = CompletedModel::new();
    assert_eq!(model.assignments.len(), 0);
    assert_eq!(model.function_interps.len(), 0);
}

#[test]
fn test_completed_model_eval() {
    let mut model = CompletedModel::new();
    let term = TermId::new(1);
    let value = TermId::new(2);

    model.set(term, value);
    assert_eq!(model.eval(term), Some(value));
    assert_eq!(model.eval(TermId::new(99)), None);
}

#[test]
fn test_function_interpretation_lookup() {
    // Create a function with arity 2 (domain has 2 sorts)
    let mut domain = SmallVec::new();
    domain.push(SortId::new(1));
    domain.push(SortId::new(1));

    let mut interp = FunctionInterpretation::new(
        Spur::try_from_usize(1).expect("valid spur"),
        domain,
        SortId::new(1),
    );

    let args = vec![TermId::new(1), TermId::new(2)];
    let result = TermId::new(10);
    interp.add_entry(args.clone(), result);

    assert_eq!(interp.lookup(&args), Some(result));
    assert_eq!(interp.lookup(&[TermId::new(99)]), None);
}

#[test]
fn test_function_interpretation_else_value() {
    let mut interp = FunctionInterpretation::new(
        Spur::try_from_usize(1).expect("valid spur"),
        SmallVec::new(),
        SortId::new(1),
    );

    let else_val = TermId::new(42);
    interp.else_value = Some(else_val);

    assert_eq!(interp.lookup(&[TermId::new(99)]), Some(else_val));
}

#[test]
fn test_function_interpretation_max_occurrence() {
    // Create a function with arity 1 (domain has 1 sort)
    let mut domain = SmallVec::new();
    domain.push(SortId::new(1));

    let mut interp = FunctionInterpretation::new(
        Spur::try_from_usize(1).expect("valid spur"),
        domain,
        SortId::new(1),
    );

    let result1 = TermId::new(10);
    let result2 = TermId::new(20);

    interp.add_entry(vec![TermId::new(1)], result1);
    interp.add_entry(vec![TermId::new(2)], result1);
    interp.add_entry(vec![TermId::new(3)], result2);

    assert_eq!(interp.max_occurrence_result(), Some(result1));
}

#[test]
fn test_projection_function_def() {
    let mut proj = ProjectionFunctionDef::new(0, SortId::new(1));

    let value1 = TermId::new(1);
    let term1 = TermId::new(10);
    proj.add_value(value1, term1);

    assert_eq!(proj.project(value1), Some(term1));
    assert_eq!(proj.values.len(), 1);
}

#[test]
fn test_model_completer_creation() {
    let completer = ModelCompleter::new();
    assert_eq!(completer.stats.num_completions, 0);
}

#[test]
fn test_macro_solver_creation() {
    let solver = MacroSolver::new();
    assert_eq!(solver.stats.num_macros_found, 0);
}

#[test]
fn test_model_fixer_creation() {
    let fixer = ModelFixer::new();
    assert_eq!(fixer.stats.num_fixes, 0);
}

#[test]
fn test_uninterpreted_sort_handler_creation() {
    let handler = UninterpretedSortHandler::new();
    assert_eq!(handler.max_universe_size, 8);
}

#[test]
fn test_uninterpreted_sort_handler_custom_size() {
    let handler = UninterpretedSortHandler::with_max_size(16);
    assert_eq!(handler.max_universe_size, 16);
}

#[test]
fn test_arithmetic_projection() {
    let _proj = ArithmeticProjection::new(true);
}

#[test]
fn test_completion_error_display() {
    let err = CompletionError::CompletionFailed("test".to_string());
    assert!(format!("{}", err).contains("test"));
}

// ========  ========
// Macro occurs-check coverage
//
// `MacroSolver::get_children` used to enumerate 17 term kinds and fall
// through to "no children" for everything else, so `contains_function` --
// the occurs-check deciding whether `forall x. f(x) = rhs` is a safe macro
// -- walked straight past every string, array, bit-vector, FP, `Distinct`,
// `Xor`, quantifier and `Let` node.  An `f` hiding under any of them was
// invisible and the ill-founded recursive definition was installed as a
// function interpretation.
// ========  ========

/// Build `forall x:sort. f(x) = rhs(f(x))` and ask the macro solver.
fn macro_from_body(m: &mut TermManager, var_sort: SortId, body: TermId) -> QuantifiedFormula {
    let term = m.mk_forall([("x", var_sort)], body);
    let x_name = m.intern_str("x");
    let mut bound_vars: SmallVec<[(Spur, SortId); 4]> = SmallVec::new();
    bound_vars.push((x_name, var_sort));
    QuantifiedFormula::new(term, bound_vars, body, true)
}

/// `forall x:String. f(x) = (str.++ (f x) "a")` is ill-founded: `f` occurs
/// in the right-hand side under a `StrConcat`.  It must NOT be accepted.
#[test]
fn recursive_string_definition_is_not_a_macro() {
    let mut m = TermManager::new();
    let str_sort = m.sorts.string_sort();
    let x = m.mk_var("x", str_sort);
    let f_x = m.mk_apply("f", [x], str_sort);
    let a = m.mk_string_lit("a");
    let rhs = m.mk_str_concat(f_x, a);
    let body = m.mk_eq(f_x, rhs);
    let quant = macro_from_body(&mut m, str_sort, body);

    let f = m.intern_str("f");
    let solver = MacroSolver::new();
    assert!(
        solver.contains_function(rhs, f, &m),
        "the occurs-check must see `f` under `str.++`"
    );

    let mut solver = MacroSolver::new();
    let found = solver
        .solve_macros(core::slice::from_ref(&quant), &mut m)
        .expect("macro solving must not error");
    assert!(
        found.is_empty(),
        "an ill-founded recursive string definition must be rejected as a macro"
    );
}

/// `forall x:Int. f(x) = (select (store a x (f x)) x)` is ill-founded:
/// `f` occurs under `Select`/`Store`, neither of which the old edge list
/// enumerated.
#[test]
fn recursive_array_definition_is_not_a_macro() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let array_sort = m.sorts.array(int_sort, int_sort);
    let x = m.mk_var("x", int_sort);
    let f_x = m.mk_apply("f", [x], int_sort);
    let arr = m.mk_apply("a", [], array_sort);
    let stored = m.mk_store(arr, x, f_x);
    let rhs = m.mk_select(stored, x);
    let body = m.mk_eq(f_x, rhs);
    let quant = macro_from_body(&mut m, int_sort, body);

    let f = m.intern_str("f");
    let solver = MacroSolver::new();
    assert!(
        solver.contains_function(rhs, f, &m),
        "the occurs-check must see `f` under `select`/`store`"
    );

    let mut solver = MacroSolver::new();
    let found = solver
        .solve_macros(core::slice::from_ref(&quant), &mut m)
        .expect("macro solving must not error");
    assert!(
        found.is_empty(),
        "an ill-founded recursive array definition must be rejected as a macro"
    );
}

/// A genuinely non-recursive definition still IS a macro -- the fix must
/// tighten the occurs-check, not disable macro extraction.
#[test]
fn non_recursive_definition_is_still_a_macro() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let array_sort = m.sorts.array(int_sort, int_sort);
    let x = m.mk_var("x", int_sort);
    let f_x = m.mk_apply("f", [x], int_sort);
    let arr = m.mk_apply("a", [], array_sort);
    let rhs = m.mk_select(arr, x);
    let body = m.mk_eq(f_x, rhs);
    let quant = macro_from_body(&mut m, int_sort, body);

    let f = m.intern_str("f");
    let mut solver = MacroSolver::new();
    let found = solver
        .solve_macros(core::slice::from_ref(&quant), &mut m)
        .expect("macro solving must not error");
    assert!(
        found.contains_key(&f),
        "`f(x) = (select a x)` is well-founded and must still be a macro"
    );
}

/// The occurs-check reaches every syntactic position, including the ones
/// under quantifiers, `let` bindings, `distinct`, `xor` and bit-vector
/// operators -- each of which the retired 17-kind edge list treated as a
/// leaf.
#[test]
fn occurs_check_reaches_every_kind_of_position() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int_sort);
    let f_x = m.mk_apply("f", [x], int_sort);
    let f = m.intern_str("f");
    let solver = MacroSolver::new();

    // Under a nested quantifier body.
    let y = m.mk_var("y", int_sort);
    let inner_eq = m.mk_eq(y, f_x);
    let nested = m.mk_forall([("y", int_sort)], inner_eq);
    assert!(solver.contains_function(nested, f, &m));

    // Under `distinct`.
    let zero = m.mk_int(0);
    let distinct = m.mk_distinct([f_x, zero]);
    assert!(solver.contains_function(distinct, f, &m));

    // Under `xor`.
    let p = m.mk_apply("p", [], bool_sort);
    let is_zero = m.mk_eq(f_x, zero);
    let xor = m.mk_xor(p, is_zero);
    assert!(solver.contains_function(xor, f, &m));

    // Under a quantifier *pattern* (trigger) with an `f`-free body.
    let trigger_body = m.mk_eq(y, zero);
    let with_pattern = m.mk_forall_with_patterns([("y", int_sort)], trigger_body, [vec![f_x]]);
    assert!(
        solver.contains_function(with_pattern, f, &m),
        "a trigger mentioning `f` is still an occurrence of `f`"
    );

    // A term with no `f` anywhere stays negative.
    let g_x = m.mk_apply("g", [x], int_sort);
    let clean = m.mk_distinct([g_x, zero]);
    assert!(!solver.contains_function(clean, f, &m));
}

/// A quantifier's trigger term is no point of a function.  The encoder
/// internalizes `forall i. (>= (f i) 0)` with its binder as a constant, so
/// `(f i)` is an application of the term arena and the candidate model gives
/// it a row – and gives the stray `i` a value of its own (the arithmetic
/// solver's `0` for an unconstrained variable; `7` here, so the point does
/// not hide behind a real one).  Harvested, that row was the entry `[7] -> 2`:
/// a point no assertion mentions (the complete instantiation instantiated at
/// it, minting an `(f 0)` of its own on the suite's `x ∈ {1, 2, 3}` goal), a
/// shadow over the real `f(0)` when the artifact's value met a real point
/// and the artifact came first in the table's iteration, and the value
/// `eval_apply` answered for the body's evaluation at that point.
#[test]
fn a_pattern_term_is_not_harvested_as_a_function_point() {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let zero = m.mk_int(0);
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    let seven = m.mk_int(7);
    let i = m.mk_var("i", int);
    let f_i = m.mk_apply("f", [i], int);
    let f_zero = m.mk_apply("f", [zero], int);
    let body = m.mk_ge(f_i, zero);
    let term = m.mk_forall([("i", int)], body);
    let quantifier = QuantifiedFormula::new(
        term,
        smallvec::smallvec![(var_name(&m, i), int)],
        body,
        true,
    );
    let func = match &m.get(f_zero).map(|t| t.kind.clone()) {
        Some(TermKind::Apply { func, .. }) => *func,
        other => panic!("expected an application, got {other:?}"),
    };

    let mut partial: FxHashMap<TermId, TermId> = FxHashMap::default();
    partial.insert(f_zero, one);
    partial.insert(i, seven); // the candidate model's reading of the stray binder
    partial.insert(f_i, two);
    let model = ModelCompleter::new()
        .complete(&partial, &[quantifier], &mut m)
        .expect("a ground partial model completes");

    let interp = &model.function_interps[&func];
    assert_eq!(
        interp.lookup(&[zero]),
        Some(one),
        "the real point keeps its own value, whatever the table's iteration order"
    );
    assert!(
        !interp.entries.iter().any(|e| e.result == two),
        "the trigger term's row is not an entry: {:?}",
        interp.entries
    );
    assert_ne!(
        model.eval_apply(func, &[seven]),
        Some(two),
        "`f(7)` is the completion's choice, not the stray binder's row"
    );
}

/// The interned name of a `Var` term.
fn var_name(m: &TermManager, v: TermId) -> Spur {
    match m.get(v).map(|t| &t.kind) {
        Some(TermKind::Var(n)) => *n,
        other => panic!("expected a variable, got {other:?}"),
    }
}
