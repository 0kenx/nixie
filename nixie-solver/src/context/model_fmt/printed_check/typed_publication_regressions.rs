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

/// A one-argument numeral-keyed table is read by lookup: the first row of
/// a repeated key wins, an `Int` key meets a `Real` argument of the same
/// value, an absent key is the `else`, and the lookup agrees with the
/// chain the scan builds.
#[test]
fn a_numeral_keyed_table_reads_by_lookup() {
    let mut ctx = Context::new();
    let int = ctx.terms.sorts.int_sort;
    let (one, two, ten, twenty, thirty) = (
        ctx.terms.mk_int(1),
        ctx.terms.mk_int(2),
        ctx.terms.mk_int(10),
        ctx.terms.mk_int(20),
        ctx.terms.mk_int(30),
    );
    let one_real = ctx.terms.mk_real(num_rational::Rational64::from_integer(1));
    let table = vec![(vec![one], ten), (vec![two], twenty), (vec![one], thirty)];
    let by_numeral = single_numeral_keys(&table, &ctx.terms).expect("every key is a numeral");
    assert_eq!(by_numeral.len(), 2);
    assert_eq!(
        by_numeral[&num_rational::BigRational::from_integer(1.into())],
        ten
    );
    let function = PrintedFunction {
        entries: table,
        else_value: ctx.terms.mk_int(0),
        parameters: vec![ctx.terms.mk_var("x", int)],
        by_numeral: Some(by_numeral),
    };
    let scanned = PrintedFunction {
        by_numeral: None,
        ..function.clone()
    };
    for arg in [one, two, one_real, ctx.terms.mk_int(7)] {
        assert_eq!(
            function.apply(&[arg], &mut ctx.terms),
            scanned.apply(&[arg], &mut ctx.terms)
        );
    }
    assert_eq!(function.apply(&[one_real], &mut ctx.terms), ten);
    // A key that is not a numeral leaves the chain the only reading.
    let free = ctx.terms.mk_var("k", int);
    assert!(single_numeral_keys(&[(vec![free], ten)], &ctx.terms).is_none());
    // A table of two arguments is not indexed either.
    assert!(single_numeral_keys(&[(vec![one, two], ten)], &ctx.terms).is_none());
}
