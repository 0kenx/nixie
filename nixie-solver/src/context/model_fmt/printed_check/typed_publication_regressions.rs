//! `typed_publication_regressions`: tests for `printed_check`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn datatype_array_values_are_typed_before_constructor_validation() {
    let mut ctx = Context::new();
    ctx.execute_script(
        "(declare-datatype E ((ea)(eb)))
            (declare-const a (Array Int E))",
    )
    .expect("declarations");
    let mut parse = ParseBack {
        sorts: ctx.witness_sorts(),
        constructors: ctx.value_constructors(),
        witnesses: FxHashMap::default(),
        created: Vec::new(),
    };
    let base = ctx
        .parse_printed_value("((as const (Array Int E)) ea)", &mut parse)
        .expect("typed const array");
    let stored = ctx
        .parse_printed_value("(store ((as const (Array Int E)) ea) 0 ea)", &mut parse)
        .expect("typed store");
    let equal = ctx.terms.mk_eq(base, stored);
    assert_eq!(ctx.ground_truth(equal, &FxHashSet::default()), Some(true));
    let different = ctx
        .parse_printed_value("(store ((as const (Array Int E)) ea) 0 eb)", &mut parse)
        .expect("typed different store");
    let equal = ctx.terms.mk_eq(base, different);
    assert_eq!(ctx.ground_truth(equal, &FxHashSet::default()), Some(false));
}

#[test]
fn witnesses_inside_array_values_are_typed_without_touching_strings() {
    let mut ctx = Context::new();
    ctx.execute_script("(declare-sort U 0)(declare-const a (Array Int U))")
        .expect("declarations");
    let mut parse = ParseBack {
        sorts: ctx.witness_sorts(),
        constructors: ctx.value_constructors(),
        witnesses: FxHashMap::default(),
        created: Vec::new(),
    };
    let array = ctx
        .parse_printed_value("((as const (Array Int U)) @uc_U_17)", &mut parse)
        .expect("typed witness");
    let zero = ctx.terms.mk_int(0);
    let read = ctx.terms.mk_select(array, zero);
    let witness = ctx
        .parse_printed_value("@uc_U_17", &mut parse)
        .expect("same witness");
    let equal = ctx.terms.mk_eq(read, witness);
    let witnesses = parse.witnesses.values().copied().collect();
    assert_eq!(ctx.ground_truth(equal, &witnesses), Some(true));
}
