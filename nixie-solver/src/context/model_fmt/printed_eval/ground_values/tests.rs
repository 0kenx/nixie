//! `tests`: tests for `ground_values`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn deep_constructor_values_use_a_flat_arena() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let (mut ctx, sort, _) = context();
            let mut a = ctx.terms.mk_dt_constructor("nil", [], sort);
            let mut b = a;
            let zero = ctx.terms.mk_int(0);
            let one = ctx.terms.mk_int(1);
            a = ctx.terms.mk_dt_constructor("cons", [zero, a], sort);
            b = ctx.terms.mk_dt_constructor("cons", [one, b], sort);
            for _ in 0..20_000 {
                a = ctx.terms.mk_dt_constructor("cons", [zero, a], sort);
                b = ctx.terms.mk_dt_constructor("cons", [zero, b], sort);
            }
            let equality = ctx
                .terms
                .intern_term(TermKind::Eq(a, b), ctx.terms.sorts.bool_sort);
            // The comparison work cap may decline, but construction, copying,
            // comparison, and destruction must never recurse on the list.
            assert_ne!(
                ctx.ground_truth(equality, &FxHashSet::default()),
                Some(true)
            );
        })
        .expect("worker")
        .join()
        .expect("heap walk");
}

#[test]
fn exact_big_values_compare_across_numeric_representations() {
    let (mut ctx, sort, _) = context();
    let tail = ctx.terms.mk_dt_constructor("nil", [], sort);
    let huge = ctx.terms.mk_int(num_bigint::BigInt::from(1) << 129usize);
    let cons = ctx.terms.mk_dt_constructor("cons", [huge, tail], sort);
    let select = ctx
        .terms
        .mk_dt_selector("hd", cons, ctx.terms.sorts.int_sort);
    let equality = ctx
        .terms
        .intern_term(TermKind::Eq(select, huge), ctx.terms.sorts.bool_sort);
    assert_eq!(
        ctx.ground_truth(equality, &FxHashSet::default()),
        Some(true)
    );
}

/// A context with the list datatype `L`, an uninterpreted sort `U`, and
/// one constant of each declared: `(context, L, U)`.
fn context() -> (Context, SortId, SortId) {
    let mut ctx = Context::new();
    let script = "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
                      (declare-sort U 0)\n(declare-const l1 L)\n(declare-const u1 U)\n";
    assert!(ctx.execute_script(script).is_ok());
    let sort_of = |ctx: &Context, name: &str| {
        ctx.declared_consts
            .iter()
            .find(|decl| decl.name == name)
            .map(|decl| decl.sort)
    };
    let (Some(list), Some(uninterpreted)) = (sort_of(&ctx, "l1"), sort_of(&ctx, "u1")) else {
        panic!("the declarations are in scope");
    };
    (ctx, list, uninterpreted)
}

/// `[n₀, n₁, …]` as a constructor term.
fn list(ctx: &mut Context, sort: SortId, items: &[i64]) -> TermId {
    let mut out = ctx.terms.mk_dt_constructor("nil", [], sort);
    for &item in items.iter().rev() {
        let head = ctx.terms.mk_int(item);
        out = ctx.terms.mk_dt_constructor("cons", [head, out], sort);
    }
    out
}

/// `d00239`'s first check: an equality between an `ite` over
/// `(+ 1 (- 1))` and a list, and a `distinct` of lists – both open to the
/// exact evaluator, both read by value, and nothing interned for it.
#[test]
fn an_ite_over_a_closed_condition_and_a_distinct_of_lists_are_read() {
    let (mut ctx, sort, _) = context();
    let none = FxHashSet::default();
    let one = ctx.terms.mk_int(1);
    let minus_one = ctx.terms.mk_neg(one);
    let zero_sum = ctx.terms.mk_add([one, minus_one]);
    let zero = ctx.terms.mk_int(0);
    let condition = ctx.terms.mk_eq(zero_sum, zero);
    let then_list = list(&mut ctx, sort, &[2, 2]);
    let else_list = list(&mut ctx, sort, &[6]);
    let chosen = ctx.terms.mk_ite(condition, then_list, else_list);
    let other = list(&mut ctx, sort, &[5, 2]);
    let equality = ctx.terms.mk_eq(chosen, other);
    let same = list(&mut ctx, sort, &[2, 2]);
    let holds = ctx.terms.mk_eq(chosen, same);
    let a = list(&mut ctx, sort, &[3]);
    let b = list(&mut ctx, sort, &[0, 2]);
    let apart = ctx.terms.mk_distinct([a, b]);
    let c = list(&mut ctx, sort, &[3]);
    let repeated = ctx.terms.mk_distinct([a, b, c]);
    let interned = ctx.terms.len();
    assert_eq!(ctx.ground_truth(equality, &none), Some(false));
    assert_eq!(ctx.ground_truth(holds, &none), Some(true));
    assert_eq!(ctx.ground_truth(apart, &none), Some(true));
    assert_eq!(ctx.ground_truth(repeated, &none), Some(false));
    assert_eq!(ctx.terms.len(), interned, "the reading interns no term");
}

/// A read of a printed store chain into a datatype: by value, at a key
/// it names and at one it does not (the default); a selector of the
/// value read.
#[test]
fn a_read_of_a_list_valued_store_chain_is_decided() {
    let (mut ctx, sort, _) = context();
    let none = FxHashSet::default();
    let int = ctx.terms.sorts.int_sort;
    let array_sort = ctx.terms.sorts.array(int, sort);
    let nil = list(&mut ctx, sort, &[]);
    let base = ctx
        .terms
        .mk_apply(nixie_core::smtlib::CONST_ARRAY_FUNC, [nil], array_sort);
    let zero = ctx.terms.mk_int(0);
    let one_list = list(&mut ctx, sort, &[1]);
    let chain = ctx.terms.mk_store(base, zero, one_list);
    let read_zero = ctx.terms.mk_select(chain, zero);
    let two_list = list(&mut ctx, sort, &[2]);
    let wrong = ctx.terms.mk_eq(read_zero, two_list);
    assert_eq!(ctx.ground_truth(wrong, &none), Some(false), "a[0] = [1]");
    let three = ctx.terms.mk_int(3);
    let read_three = ctx.terms.mk_select(chain, three);
    let default = ctx.terms.mk_eq(read_three, nil);
    assert_eq!(ctx.ground_truth(default, &none), Some(true), "a[3] = nil");
    let shorter = list(&mut ctx, sort, &[]);
    let longer = list(&mut ctx, sort, &[1, 1]);
    let apart = ctx.terms.mk_distinct([read_zero, shorter, longer]);
    assert_eq!(
        ctx.ground_truth(apart, &none),
        Some(true),
        "[1], [], [1, 1]"
    );
}

/// An array of arrays into an uninterpreted sort (recheck 17's `b05`,
/// `#P2b-89` one level down): a read of a read is decided by value, and
/// two array values compare by their entries and defaults.
#[test]
fn a_read_of_a_read_of_an_array_of_arrays_is_decided() {
    let (mut ctx, _, uninterpreted) = context();
    let int = ctx.terms.sorts.int_sort;
    let inner_sort = ctx.terms.sorts.array(int, uninterpreted);
    let outer_sort = ctx.terms.sorts.array(int, inner_sort);
    let w0 = ctx.terms.mk_var("w0", uninterpreted);
    let w1 = ctx.terms.mk_var("w1", uninterpreted);
    let witnesses: FxHashSet<TermId> = [w0, w1].into_iter().collect();
    let zero = ctx.terms.mk_int(0);
    let one = ctx.terms.mk_int(1);
    let inner_base = ctx
        .terms
        .mk_apply(nixie_core::smtlib::CONST_ARRAY_FUNC, [w0], inner_sort);
    let outer_base = ctx.terms.mk_apply(
        nixie_core::smtlib::CONST_ARRAY_FUNC,
        [inner_base],
        outer_sort,
    );
    // `a = [0 ↦ [0 ↦ w0]]`, read at `a[0][0]` and at `a[1][0]` (the
    // outer default, whose default is `w0` as well).
    let entry = ctx.terms.mk_store(inner_base, zero, w0);
    let printed = ctx.terms.mk_store(outer_base, zero, entry);
    let at_zero = ctx.terms.mk_select(printed, zero);
    let read_zero = ctx.terms.mk_select(at_zero, zero);
    let at_one = ctx.terms.mk_select(printed, one);
    let read_one = ctx.terms.mk_select(at_one, zero);
    let holds = ctx.terms.mk_eq(read_zero, w0);
    assert_eq!(ctx.ground_truth(holds, &witnesses), Some(true));
    let other = ctx.terms.mk_eq(read_one, w1);
    assert_eq!(
        ctx.ground_truth(other, &witnesses),
        Some(false),
        "a[1][0] reads the default w0, not w1"
    );
    // Two inner arrays: equal by value though spelled apart, and apart
    // where an entry differs; over `Int`, two defaults that differ make
    // them differ.
    let same = ctx.terms.mk_eq(at_zero, entry);
    assert_eq!(ctx.ground_truth(same, &witnesses), Some(true));
    let changed = ctx.terms.mk_store(inner_base, zero, w1);
    let apart = ctx.terms.mk_eq(at_zero, changed);
    assert_eq!(ctx.ground_truth(apart, &witnesses), Some(false));
    let other_base = ctx
        .terms
        .mk_apply(nixie_core::smtlib::CONST_ARRAY_FUNC, [w1], inner_sort);
    let defaults = ctx.terms.mk_eq(inner_base, other_base);
    assert_eq!(ctx.ground_truth(defaults, &witnesses), Some(false));
}

/// Witnesses compare by identity (two witnesses are two elements); a
/// declared constant is no value, and its comparison stays open.
#[test]
fn witnesses_compare_by_identity_and_a_symbol_stays_open() {
    let (mut ctx, sort, uninterpreted) = context();
    let w0 = ctx.terms.mk_var("w0", uninterpreted);
    let w1 = ctx.terms.mk_var("w1", uninterpreted);
    let witnesses: FxHashSet<TermId> = [w0, w1].into_iter().collect();
    let apart = ctx.terms.mk_eq(w0, w1);
    assert_eq!(ctx.ground_truth(apart, &witnesses), Some(false));
    let symbol = ctx.terms.mk_var("l1", sort);
    let one_list = list(&mut ctx, sort, &[1]);
    let open = ctx.terms.mk_eq(symbol, one_list);
    assert_eq!(ctx.ground_truth(open, &witnesses), None);
    let u1 = ctx.terms.mk_var("u1", uninterpreted);
    let open = ctx.terms.mk_eq(w0, u1);
    assert_eq!(ctx.ground_truth(open, &witnesses), None);
}

/// String literals are values (issue #191): two arrays of strings that
/// differ at one stored index read apart, a read reads its string, and two
/// literals of one spelling read equal. Without a string value an assertion
/// over a string read nothing, and the net let a wrong model through.
#[test]
fn arrays_of_strings_are_read_by_value() {
    let (mut ctx, _, _) = context();
    let none = FxHashSet::default();
    let int = ctx.terms.sorts.int_sort;
    let string = ctx.terms.sorts.string_sort();
    let array_sort = ctx.terms.sorts.array(int, string);
    let empty = ctx.terms.mk_string_lit("");
    let base = ctx
        .terms
        .mk_apply(nixie_core::smtlib::CONST_ARRAY_FUNC, [empty], array_sort);
    let one = ctx.terms.mk_int(1);
    let x = ctx.terms.mk_string_lit("x");
    let y = ctx.terms.mk_string_lit("y");
    let with_x = ctx.terms.mk_store(base, one, x);
    let with_y = ctx.terms.mk_store(base, one, y);
    let apart = ctx.terms.mk_eq(with_x, with_y);
    assert_eq!(ctx.ground_truth(apart, &none), Some(false), "x ≠ y at 1");
    let read = ctx.terms.mk_select(with_x, one);
    let reads_x = ctx.terms.mk_eq(read, x);
    assert_eq!(ctx.ground_truth(reads_x, &none), Some(true), "a[1] = x");
    let again = ctx.terms.mk_store(base, one, x);
    let same = ctx.terms.mk_eq(with_x, again);
    assert_eq!(ctx.ground_truth(same, &none), Some(true));
}

/// Two arrays over a small finite index sort – `Bool`, a bit-vector sort of
/// at most ten bits – whose defaults differ are decided at the indices
/// neither names.  `a = ((as const ..) #b00)` against `b = (store ((as
/// const ..) #b01) #b0 #b00)` agree at the one index either writes and are
/// apart at the other; the reading used to stop open there (over an
/// infinite index sort a differing default is an index neither names, and
/// only that case was read), and `(get-value ((distinct a b)))` echoed its
/// term beside a model the two arrays differ in.  Past ten bits of index
/// the reading stays open: nothing enumerates that domain.
#[test]
fn arrays_over_a_small_finite_index_sort_are_decided_at_their_unnamed_indices() {
    let (mut ctx, _, _) = context();
    let none = FxHashSet::default();
    const CONST: &str = nixie_core::smtlib::CONST_ARRAY_FUNC;
    for (width, decided) in [(1u32, Some(false)), (10, Some(false)), (11, None)] {
        let index = ctx.terms.sorts.bitvec(width);
        let value = ctx.terms.sorts.bitvec(2);
        let array_sort = ctx.terms.sorts.array(index, value);
        let zero = ctx.terms.mk_bitvec(0u32, 2);
        let one = ctx.terms.mk_bitvec(1u32, 2);
        let at_zero = ctx.terms.mk_bitvec(0u32, width);
        let a = ctx.terms.mk_apply(CONST, [zero], array_sort);
        let base_b = ctx.terms.mk_apply(CONST, [one], array_sort);
        let b = ctx.terms.mk_store(base_b, at_zero, zero);
        let apart = ctx.terms.mk_eq(a, b);
        assert_eq!(
            ctx.ground_truth(apart, &none),
            decided,
            "width {width}: equal at the written index, apart at the default"
        );
        // The default written over itself changes nothing: equal defaults
        // and agreeing entries are equal at every index, named or not.
        let a_again = ctx.terms.mk_store(a, at_zero, zero);
        let unchanged = ctx.terms.mk_eq(a, a_again);
        assert_eq!(ctx.ground_truth(unchanged, &none), Some(true));
    }
    // `Bool` as the index sort: two indices, one named.
    let boolean = ctx.terms.sorts.bool_sort;
    let int = ctx.terms.sorts.int_sort;
    let array_sort = ctx.terms.sorts.array(boolean, int);
    let (zero, one) = (ctx.terms.mk_int(0), ctx.terms.mk_int(1));
    let (f, t) = (ctx.terms.mk_bool(false), ctx.terms.mk_bool(true));
    let a = ctx.terms.mk_apply(CONST, [zero], array_sort);
    let base_b = ctx.terms.mk_apply(CONST, [one], array_sort);
    let b = ctx.terms.mk_store(base_b, f, zero);
    let eq = ctx.terms.mk_eq(a, b);
    assert_eq!(ctx.ground_truth(eq, &none), Some(false));
    let a_again = ctx.terms.mk_store(a, t, zero);
    let eq = ctx.terms.mk_eq(a, a_again);
    assert_eq!(ctx.ground_truth(eq, &none), Some(true));
}
