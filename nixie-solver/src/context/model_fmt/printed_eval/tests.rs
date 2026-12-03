//! Tests for `printed_eval`, kept in a file of their own so the production
//! module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn has_ite(term: TermId, manager: &nixie_core::ast::TermManager) -> bool {
    let mut stack = vec![term];
    let mut seen = FxHashSet::default();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        let Some(node) = manager.get(current) else {
            continue;
        };
        if matches!(node.kind, TermKind::Ite(..)) {
            return true;
        }
        stack.extend(nixie_core::ast::traversal::get_children(&node.kind));
    }
    false
}

/// `(ite (= x 1) 10 (ite (= 2 x) 20 (ite (= x 1) 30 40)))`: the first row
/// whose key matches wins, as the chain reads.
fn chain(ctx: &mut Context, x: TermId) -> TermId {
    let t = &mut ctx.terms;
    let (one, two) = (t.mk_int(1), t.mk_int(2));
    let (ten, twenty, thirty, forty) = (t.mk_int(10), t.mk_int(20), t.mk_int(30), t.mk_int(40));
    let third_guard = t.mk_eq(x, one);
    let inner = t.mk_ite(third_guard, thirty, forty);
    let second_guard = t.mk_eq(two, x);
    let middle = t.mk_ite(second_guard, twenty, inner);
    let first_guard = t.mk_eq(x, one);
    t.mk_ite(first_guard, ten, middle)
}

#[test]
fn a_chain_of_numeral_rows_is_one_table_read() {
    let mut ctx = Context::new();
    let x = ctx.terms.mk_var("x", ctx.terms.sorts.int_sort);
    let y = ctx.terms.mk_var("y", ctx.terms.sorts.int_sort);
    let table = chain(&mut ctx, x);
    // Inside a comparison: the chain is the read, the rest of the body its
    // context.
    let zero = ctx.terms.mk_int(0);
    let body = ctx.terms.mk_ge(table, zero);
    let reads = ctx.table_reads(body, &[x]);
    assert_eq!(reads.len(), 1);
    assert_eq!(reads[0].head, table);
    assert_eq!(reads[0].variable, x);
    assert_eq!(
        reads[0].rows.len(),
        2,
        "the first row of a repeated key wins"
    );
    let ten = ctx.terms.mk_int(10);
    let twenty = ctx.terms.mk_int(20);
    let forty = ctx.terms.mk_int(40);
    assert_eq!(
        reads[0].rows[&num_rational::BigRational::from_integer(BigInt::from(1))],
        ten
    );
    assert_eq!(
        reads[0].rows[&num_rational::BigRational::from_integer(BigInt::from(2))],
        twenty
    );
    assert_eq!(reads[0].otherwise, forty);
    // The row the read picks is the chain substituted at the point.
    for point in [0, 1, 2, 3] {
        let value = ctx.terms.mk_int(point);
        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        map.insert(x, value);
        let generic = ctx.terms.substitute(body, &map);
        let key = num_rational::BigRational::from_integer(BigInt::from(point));
        let row = reads[0]
            .rows
            .get(&key)
            .copied()
            .unwrap_or(reads[0].otherwise);
        map.insert(reads[0].head, row);
        let by_table = ctx.terms.substitute(body, &map);
        assert_eq!(generic, by_table, "point {point}");
    }
    // Both variables bound: still one read, over `x`.
    assert_eq!(ctx.table_reads(body, &[x, y]).len(), 1);
    assert!(ctx.table_reads(body, &[y]).is_empty());
}

#[test]
fn a_chain_of_another_shape_is_not_a_table_read() {
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let y = ctx.terms.mk_var("y", int);
    let (one, zero) = (ctx.terms.mk_int(1), ctx.terms.mk_int(0));
    // A row value that reads the variable.
    let x_is_one = ctx.terms.mk_eq(x, one);
    let row_reads_x = ctx.terms.mk_ite(x_is_one, x, zero);
    assert!(ctx.table_reads(row_reads_x, &[x]).is_empty());
    // An `else` that reads the variable.
    let else_reads_x = ctx.terms.mk_ite(x_is_one, zero, x);
    assert!(ctx.table_reads(else_reads_x, &[x]).is_empty());
    // A key that is another variable, a key that is free, an order guard.
    let x_is_y = ctx.terms.mk_eq(x, y);
    let keyed_by_y = ctx.terms.mk_ite(x_is_y, one, zero);
    assert!(ctx.table_reads(keyed_by_y, &[x, y]).is_empty());
    assert!(ctx.table_reads(keyed_by_y, &[x]).is_empty());
    let x_lt_one = ctx.terms.mk_lt(x, one);
    let ordered = ctx.terms.mk_ite(x_lt_one, one, zero);
    assert!(ctx.table_reads(ordered, &[x]).is_empty());
    // A chain over `x` whose `else` is a chain over `y`: the outer chain
    // is no table, the inner one is.
    let y_is_one = ctx.terms.mk_eq(y, one);
    let inner = ctx.terms.mk_ite(y_is_one, one, zero);
    let outer = ctx.terms.mk_ite(x_is_one, zero, inner);
    let reads = ctx.table_reads(outer, &[x, y]);
    assert_eq!(reads.len(), 1);
    assert_eq!(reads[0].variable, y);
}

#[test]
fn a_ground_point_of_a_printed_table_expands_to_its_row() {
    let mut ctx = Context::new();
    ctx.execute_script(
        "(declare-fun f (Int) Int)
         (declare-const c Int)
         (declare-const d Int)
         (assert (= c 40))
         (assert (= d 41))
         (assert (= (f c) 7))
         (assert (= (f d) 9))
         (assert (forall ((x Int)) (>= (f x) 0)))",
    )
    .expect("declarations and assertions");
    assert_eq!(ctx.check_sat(), crate::solver::SolverResult::Sat);
    let (printed, mut parse) = ctx.printed_constants().expect("a printed reading");
    let funcs = ctx
        .printed_functions(&mut parse)
        .expect("printed functions");
    assert!(funcs.contains_key("f"), "the table is printed");
    let c = *printed
        .keys()
        .find(|&&k| {
            matches!(
                ctx.terms.get(k).map(|d| &d.kind),
                Some(TermKind::Var(name)) if ctx.terms.resolve_str(*name) == "c"
            )
        })
        .expect("c is printed");
    let int_sort = ctx.terms.sorts.int_sort;
    let applied = ctx.terms.mk_apply("f", [c], int_sort);
    let seven = ctx.terms.mk_int(7);
    let point = ctx.terms.mk_eq(applied, seven);
    // Expanded at the symbol `c`, the point is the whole table.
    let at_symbol = ctx.expand_printed_functions(point, &funcs, &FxHashMap::default());
    assert!(has_ite(at_symbol, &ctx.terms));
    // Expanded through the printed constants, it is the row.
    let at_value = ctx.expand_printed_functions(point, &funcs, &printed);
    assert!(
        !has_ite(at_value, &ctx.terms),
        "no table is built for a ground point"
    );
    assert_eq!(
        at_value, ctx.terms.true_id,
        "the row is 7 and the point is closed to true"
    );
}

/// `(forall ((x Int)) (>= (ite (= x 1) a (ite (= x 2) b c)) 0))` over the
/// rows `a`, `b` and the `else` `c`, decided from the rows alone.
fn table_universal(ctx: &mut Context, a: i64, b: i64, c: i64) -> TermId {
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (one, two, zero) = (
        ctx.terms.mk_int(1),
        ctx.terms.mk_int(2),
        ctx.terms.mk_int(0),
    );
    let (a, b, c) = (
        ctx.terms.mk_int(a),
        ctx.terms.mk_int(b),
        ctx.terms.mk_int(c),
    );
    let x_is_one = ctx.terms.mk_eq(x, one);
    let x_is_two = ctx.terms.mk_eq(two, x);
    let inner = ctx.terms.mk_ite(x_is_two, b, c);
    let table = ctx.terms.mk_ite(x_is_one, a, inner);
    let nonneg = ctx.terms.mk_ge(table, zero);
    ctx.terms.mk_forall([("x", int)], nonneg)
}

/// `decide_closed` with the module's full budget.
fn decided(ctx: &mut Context, term: TermId) -> Option<bool> {
    let mut budget = MAX_DECIDE_STEPS;
    ctx.decide_closed(term, &mut budget)
}

/// `(forall ((x Int)) (>= (ite (= x k) v 0) 0))` with one row.
fn one_row_universal(ctx: &mut Context, key: i64, value: i64) -> TermId {
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (k, v, zero) = (
        ctx.terms.mk_int(key),
        ctx.terms.mk_int(value),
        ctx.terms.mk_int(0),
    );
    let guard = ctx.terms.mk_eq(x, k);
    let table = ctx.terms.mk_ite(guard, v, zero);
    let nonneg = ctx.terms.mk_ge(table, zero);
    ctx.terms.mk_forall([("x", int)], nonneg)
}

/// The same body with a second, shadowed row of the same key.
fn shadowed_row_universal(ctx: &mut Context, key: i64, first: i64, shadowed: i64) -> TermId {
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (k, zero) = (ctx.terms.mk_int(key), ctx.terms.mk_int(0));
    let (first, shadowed) = (ctx.terms.mk_int(first), ctx.terms.mk_int(shadowed));
    let guard = ctx.terms.mk_eq(x, k);
    let again = ctx.terms.mk_eq(x, k);
    let inner = ctx.terms.mk_ite(again, shadowed, zero);
    let table = ctx.terms.mk_ite(guard, first, inner);
    let nonneg = ctx.terms.mk_ge(table, zero);
    ctx.terms.mk_forall([("x", int)], nonneg)
}

#[test]
fn a_universal_over_a_printed_table_is_decided_by_its_rows() {
    let mut ctx = Context::new();
    // Every effective row and the default are non-negative: certified.
    let all_fine = table_universal(&mut ctx, 5, 3, 0);
    assert_eq!(decided(&mut ctx, all_fine), Some(true));
    // A negative default: refuted (by every point outside the keys).
    let negative_default = table_universal(&mut ctx, 5, 3, -1);
    assert_eq!(decided(&mut ctx, negative_default), Some(false));
    // A negative effective row: refuted, at its key.
    let negative_row = table_universal(&mut ctx, 5, -3, 0);
    assert_eq!(decided(&mut ctx, negative_row), Some(false));
    // A negative row shadowed by an earlier row of the same key is never
    // selected: still certified; without the earlier row it refutes.
    let shadowed = shadowed_row_universal(&mut ctx, 1, 5, -3);
    assert_eq!(decided(&mut ctx, shadowed), Some(true));
    let plain = one_row_universal(&mut ctx, 1, -3);
    assert_eq!(decided(&mut ctx, plain), Some(false));
}

#[test]
fn a_body_that_reads_the_variable_outside_its_table_is_not_decided_by_the_rows() {
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (one, zero, five) = (
        ctx.terms.mk_int(1),
        ctx.terms.mk_int(0),
        ctx.terms.mk_int(5),
    );
    // `(>= (+ (ite (= x 1) 5 0) x) 0)`: the rows are all non-negative, but
    // the body reads `x` as well, and at `x = -10` it is false.
    let guard = ctx.terms.mk_eq(x, one);
    let table = ctx.terms.mk_ite(guard, five, zero);
    let sum = ctx.terms.mk_add([table, x]);
    let nonneg = ctx.terms.mk_ge(sum, zero);
    let universal = ctx.terms.mk_forall([("x", int)], nonneg);
    assert_ne!(
        decided(&mut ctx, universal),
        Some(true),
        "the rows alone do not certify it"
    );
    // The rows alone, with nothing else reading `x`, still do.
    let rows_only = one_row_universal(&mut ctx, 1, 5);
    assert_eq!(decided(&mut ctx, rows_only), Some(true));
}

#[test]
fn the_exact_domain_reads_the_sort_and_the_keys() {
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let real = ctx.terms.sorts.real_sort;
    let zero = ctx.terms.mk_int(0);
    let three_halves = {
        let (n, d) = (ctx.terms.mk_int(3), ctx.terms.mk_int(2));
        ctx.terms.mk_rdiv(n, d)
    };
    let minus_five = ctx.terms.mk_int(-5);
    // An `Int` variable with a non-integer key: that row selects nothing
    // over `Int`, so a negative value in it does not refute.
    let x = ctx.terms.mk_var("x", int);
    let odd_key = ctx.terms.mk_eq(x, three_halves);
    let table = ctx.terms.mk_ite(odd_key, minus_five, zero);
    let nonneg = ctx.terms.mk_ge(table, zero);
    let universal = ctx.terms.mk_forall([("x", int)], nonneg);
    assert_eq!(decided(&mut ctx, universal), Some(true));
    // Over `Real` the same key is reached: refuted.
    let r = ctx.terms.mk_var("r", real);
    let real_zero = ctx.terms.mk_real(num_rational::Rational64::new(0, 1));
    let odd_key = ctx.terms.mk_eq(r, three_halves);
    let table = ctx.terms.mk_ite(odd_key, minus_five, real_zero);
    let nonneg = ctx.terms.mk_ge(table, real_zero);
    let universal = ctx.terms.mk_forall([("r", real)], nonneg);
    assert_eq!(decided(&mut ctx, universal), Some(false));
    // The default refutes over `Real` as over `Int`.
    let odd_key = ctx.terms.mk_eq(r, three_halves);
    let minus_half = ctx.terms.mk_real(num_rational::Rational64::new(-1, 2));
    let table = ctx.terms.mk_ite(odd_key, real_zero, minus_half);
    let nonneg = ctx.terms.mk_ge(table, real_zero);
    let universal = ctx.terms.mk_forall([("r", real)], nonneg);
    assert_eq!(decided(&mut ctx, universal), Some(false));
}

#[test]
fn an_existential_over_a_printed_table_is_decided_by_its_rows() {
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (one, five, zero) = (
        ctx.terms.mk_int(1),
        ctx.terms.mk_int(5),
        ctx.terms.mk_int(0),
    );
    let guard = ctx.terms.mk_eq(x, one);
    let table = ctx.terms.mk_ite(guard, five, zero);
    let is_five = ctx.terms.mk_eq(table, five);
    let exists = ctx.terms.mk_exists([("x", int)], is_five);
    assert_eq!(decided(&mut ctx, exists), Some(true));
    // No row and not the default: refuted, exhaustively.
    let seven = ctx.terms.mk_int(7);
    let is_seven = ctx.terms.mk_eq(table, seven);
    let exists = ctx.terms.mk_exists([("x", int)], is_seven);
    assert_eq!(decided(&mut ctx, exists), Some(false));
}

#[test]
fn a_peeled_row_outside_the_chain_is_read_as_a_row() {
    // The simplified body of a table under a comparison: `(or (= x 1) (>=
    // (ite (= x 2) b 0) 0))` – the first row peeled into a disjunct because
    // its value is non-negative.  The equality is a one-row table; with a
    // negative `b` the body is refuted at 2, and certified when no row is.
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let x = ctx.terms.mk_var("x", int);
    let (one, two, zero, minus_three, three) = (
        ctx.terms.mk_int(1),
        ctx.terms.mk_int(2),
        ctx.terms.mk_int(0),
        ctx.terms.mk_int(-3),
        ctx.terms.mk_int(3),
    );
    let x_is_one = ctx.terms.mk_eq(x, one);
    let x_is_two = ctx.terms.mk_eq(x, two);
    let table = ctx.terms.mk_ite(x_is_two, minus_three, zero);
    let nonneg = ctx.terms.mk_ge(table, zero);
    let peeled = ctx.terms.mk_or([x_is_one, nonneg]);
    let universal = ctx.terms.mk_forall([("x", int)], peeled);
    assert_eq!(decided(&mut ctx, universal), Some(false));
    let table = ctx.terms.mk_ite(x_is_two, three, zero);
    let nonneg = ctx.terms.mk_ge(table, zero);
    let peeled = ctx.terms.mk_or([x_is_one, nonneg]);
    let universal = ctx.terms.mk_forall([("x", int)], peeled);
    assert_eq!(decided(&mut ctx, universal), Some(true));
}
