//! Tests for `printed_eval`, kept in a file of their own so the production
//! module holds no test code (issue #64).

use super::*;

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
