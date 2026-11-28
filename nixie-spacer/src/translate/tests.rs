//! `tests`: tests for `translate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::PredicateApp;

/// Stack size and nesting depth for the deep-recursion test below.
///
/// The two are scaled together on purpose: what the test actually pins is
/// the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive translation needs far more
/// than that per frame and still overflows, so the regression keeps every
/// bit of its detection power. The pair used to be 1 MiB / 50_000 -- the
/// same 21 bytes -- but `mk_and` flattens its arguments, so a chain built
/// with `acc = mk_and([acc, atom])` is quadratic, and 50_000 levels cost
/// tens of GB of live terms. Never raise `DEEP_DEPTH` without raising
/// `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_translate_preserves_structure_and_ids() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort, terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let y = terms.mk_var("y", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let eq_x = terms.mk_eq(x, zero);
    let eq_y = terms.mk_eq(y, zero);
    let init = terms.mk_and([eq_x, eq_y]);
    system.add_init_rule(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("y".to_string(), terms.sorts.int_sort),
        ],
        init,
        inv,
        [x, y],
    );
    let neg = terms.mk_lt(x, zero);
    system.add_query(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("y".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x, y])],
        neg,
    );

    let (dest_terms, dest_system) =
        translate_system(&terms, &system).expect("int fragment must translate");

    // Structural identity: same predicate/rule counts and ids.
    assert_eq!(dest_system.num_predicates(), system.num_predicates());
    assert_eq!(dest_system.num_rules(), system.num_rules());
    assert_eq!(dest_system.queries().count(), 1);
    assert_eq!(dest_system.entries().count(), 1);

    // Independent arena: the translated Inv predicate exists with the same
    // arity, and its terms are valid in the fresh manager.
    let dest_inv = dest_system
        .get_predicate_by_name("Inv")
        .expect("Inv must survive translation");
    assert_eq!(dest_inv.arity(), 2);
    // The fresh manager is genuinely separate.
    assert!(dest_terms.get(dest_terms.mk_true()).is_some());
}

#[test]
fn test_translate_rejects_unsupported_sort() {
    // A bit-vector variable is outside the supported fragment, so
    // translation must fail closed rather than silently drop it.
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let bv_sort = terms.sorts.bitvec(8);
    let p = system.declare_predicate("P", [bv_sort]);
    let bv = terms.mk_var("b", bv_sort);
    let zero = terms.mk_bitvec(0, 8);
    let c = terms.mk_eq(bv, zero);
    system.add_query(
        [("b".to_string(), bv_sort)],
        [PredicateApp::new(p, [bv])],
        c,
    );

    assert!(
        translate_system(&terms, &system).is_none(),
        "bit-vector sorts must make translation fail closed"
    );
}

/// Deeply nested terms must translate without overflowing the stack.
#[test]
fn translate_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut src = TermManager::new();
            let mut system = ChcSystem::new();
            let int_sort = src.sorts.int_sort;
            let inv = system.declare_predicate("Inv", [int_sort]);

            let x = src.mk_var("x", int_sort);
            let zero = src.mk_int(0);
            let mut constraint = src.mk_eq(x, zero);
            for i in 0..DEEP_DEPTH {
                let k = src.mk_int(i);
                let atom = src.mk_ge(x, k);
                constraint = src.mk_and([constraint, atom]);
            }
            system.add_init_rule([("x".to_string(), int_sort)], constraint, inv, [x]);

            let translated = translate_system(&src, &system);
            assert!(
                translated.is_some(),
                "a deeply nested but fully supported system must translate"
            );
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep translation must return");
}

/// Structural sharing keeps translation linear in DAG size: a 60-level
/// doubling DAG would be 2^60 tree nodes without the memo.
#[test]
fn translate_is_linear_on_shared_dag() {
    let mut src = TermManager::new();
    let mut system = ChcSystem::new();
    let int_sort = src.sorts.int_sort;
    let inv = system.declare_predicate("Inv", [int_sort]);

    let x = src.mk_var("x", int_sort);
    let one = src.mk_int(1);
    let mut shared = src.mk_add([x, one]);
    for _ in 0..60 {
        shared = src.mk_add([shared, shared]);
    }
    let zero = src.mk_int(0);
    let constraint = src.mk_ge(shared, zero);
    system.add_init_rule([("x".to_string(), int_sort)], constraint, inv, [x]);

    assert!(translate_system(&src, &system).is_some());
}
