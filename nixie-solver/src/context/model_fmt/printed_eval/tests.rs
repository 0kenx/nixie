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
