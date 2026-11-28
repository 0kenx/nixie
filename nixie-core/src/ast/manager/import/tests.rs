//! `tests`: tests for `import`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn symbols_and_uninterpreted_sorts_use_the_correct_interner() {
    let mut source = TermManager::new();
    let name = source.intern_str("SourceU");
    let sort = source.sorts.intern(SortKind::Uninterpreted(name));
    let x = source.mk_var("x", sort);
    let f = source.mk_apply("f", [x], sort);
    let mut target = TermManager::new();
    target.intern_str("unrelated");
    target.sorts.intern_str("different-sort-symbol");
    let copied = target.import_term(&source, f).unwrap();
    let node = target.get(copied).unwrap();
    let SortKind::Uninterpreted(name) = target.sorts.get(node.sort).unwrap().kind else {
        panic!("wrong sort");
    };
    assert_eq!(target.resolve_str(name), "SourceU");
    assert_eq!(nixie_printer(&target, copied), "(f x)");
    assert_eq!(target.import_term(&source, f).unwrap(), copied);
}

fn nixie_printer(manager: &TermManager, term: TermId) -> String {
    crate::smtlib::Printer::new(manager).print_term(term)
}

#[test]
fn recursive_datatype_fields_and_trigger_only_terms_are_imported() {
    let mut source = TermManager::new();
    let list = source.sorts.mk_datatype_sort("List");
    let array = source.sorts.array(source.sorts.int_sort, list);
    let cons = source.sorts.intern_str("cons");
    let tail = source.sorts.intern_str("tail");
    source.sorts.declare_datatype(
        "List",
        vec![DataTypeConstructor {
            name: cons,
            selectors: smallvec::smallvec![(tail, array)],
        }],
    );
    let x = source.mk_var("x", array);
    let body = source.true_id;
    let term = source.mk_forall_with_patterns([("x", array)], body, [vec![x]]);
    let mut target = TermManager::new();
    target.sorts.bitvec(129);
    let copied = target.import_term(&source, term).unwrap();
    let TermKind::Forall { vars, patterns, .. } = &target.get(copied).unwrap().kind else {
        panic!("binder disappeared");
    };
    assert_eq!(vars[0].1, target.get(patterns[0][0]).unwrap().sort);
    let decl = target.sorts.get_datatype("List").unwrap();
    assert_eq!(decl.constructors[0].selectors[0].1, vars[0].1);
}

#[test]
fn field_ids_and_wide_literals_are_not_copied_as_local_ids() {
    let mut source = TermManager::new();
    let field = source.sorts.finite_field(7u32.into()).unwrap();
    let field_id = source.sorts.get(field).unwrap().finite_field().unwrap();
    let constant = source.intern_term(
        TermKind::FfConst {
            value: 6.into(),
            field: field_id,
        },
        field,
    );
    let mut target = TermManager::new();
    target.sorts.finite_field(5u32.into()).unwrap();
    let copied = target.import_term(&source, constant).unwrap();
    let TermKind::FfConst { field, value } = &target.get(copied).unwrap().kind else {
        panic!("wrong field value");
    };
    assert_eq!(value, &num_bigint::BigInt::from(6));
    assert_eq!(
        target.sorts.field_desc(*field).unwrap().modulus(),
        &num_bigint::BigUint::from(7u32)
    );
    let wide = (num_bigint::BigInt::from(1) << 128usize) + 19;
    let term = source.mk_bitvec(wide, 129);
    let copied = target.import_term(&source, term).unwrap();
    assert_eq!(
        source.get(term).unwrap().kind,
        target.get(copied).unwrap().kind
    );
}

#[test]
fn deep_import_uses_a_heap_stack_and_rejects_missing_references() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut source = TermManager::new();
            let sort = source.sorts.bool_sort;
            let p = source.mk_var("p", sort);
            let mut term = p;
            for _ in 0..20_000 {
                term = source.intern_term(TermKind::Xor(p, term), sort);
            }
            let mut target = TermManager::new();
            let copied = target.import_term(&source, term).unwrap();
            let mut depth = 0;
            let mut current = copied;
            while let TermKind::Xor(_, next) = target.get(current).unwrap().kind {
                depth += 1;
                current = next;
            }
            assert_eq!(depth, 20_000);
            assert!(target.import_term(&source, TermId(u32::MAX)).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}
