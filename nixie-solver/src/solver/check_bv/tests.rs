//! `tests`: tests for `check_bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::Solver;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
use smallvec::smallvec;

/// The two fact sets these tests inspect: the `bvurem` constraints and the
/// concrete bit-vector values.
type BvFacts = (Vec<(TermId, TermId, TermId)>, FxHashMap<TermId, BigInt>);

/// Run the bit-vector collector over `assertions`.
fn collect(manager: &TermManager, assertions: Vec<TermId>) -> BvFacts {
    let mut solver = Solver::new();
    solver.assertions = assertions;
    let mut values = FxHashMap::default();
    let mut or_constraints = Vec::new();
    let mut sub_constraints = Vec::new();
    let mut urem_constraints = Vec::new();
    let mut sdiv_constraints = Vec::new();
    let mut srem_constraints = Vec::new();
    let mut not_constraints = Vec::new();
    let mut xor_constraints = Vec::new();
    let mut widths = FxHashMap::default();
    solver.collect_bv_constraints(
        manager,
        &mut values,
        &mut or_constraints,
        &mut sub_constraints,
        &mut urem_constraints,
        &mut sdiv_constraints,
        &mut srem_constraints,
        &mut not_constraints,
        &mut xor_constraints,
        &mut widths,
    );
    (urem_constraints, values)
}

/// A two-conjunct `And` the builder cannot flatten into its parent – see
/// `check_dt.rs`'s twin for why `mk_and` will not do.
fn nested_and(manager: &mut TermManager, first: TermId, second: TermId) -> TermId {
    let bool_sort = manager.sorts.bool_sort;
    manager.intern_term(TermKind::And(smallvec![first, second]), bool_sort)
}

/// An asserted `(= r (bvurem a b))` is collected; the same equality inside
/// a disjunct, or under a `Not`, is conditional and must not be.
#[test]
fn only_unconditional_equalities_are_collected() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let a = manager.mk_var("a", bv8);
    let b = manager.mk_var("b", bv8);
    let r = manager.mk_var("r", bv8);
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let urem = manager.mk_bv_urem(a, b);
    let equality = manager.mk_eq(r, urem);

    let (collected, _) = collect(&manager, vec![equality]);
    assert_eq!(collected, vec![(r, a, b)]);

    // Inside one disjunct of an `Or`: satisfied by `p` alone.
    let disjunction = manager.mk_or([equality, p]);
    let (collected, _) = collect(&manager, vec![disjunction]);
    assert!(collected.is_empty());

    // Under a `Not`: the assertion says the equality does *not* hold.
    let negated = manager.mk_not(equality);
    let (collected, _) = collect(&manager, vec![negated]);
    assert!(collected.is_empty());

    // And through an `And`, which is the one node this collector descends.
    let conjunction = manager.mk_and([equality, p]);
    let (collected, _) = collect(&manager, vec![conjunction]);
    assert_eq!(collected, vec![(r, a, b)]);
}

/// Conjuncts are visited left to right, which decides `bv_values` – a later
/// literal for the same term overwrites an earlier one.
#[test]
fn later_conjuncts_win_the_value_map() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let first_value = manager.mk_bitvec(1u32, 8);
    let second_value = manager.mk_bitvec(2u32, 8);
    let first = manager.mk_eq(x, first_value);
    let second = manager.mk_eq(x, second_value);
    let assertion = nested_and(&mut manager, first, second);

    let (_, values) = collect(&manager, vec![assertion]);
    assert_eq!(values.get(&x), Some(&BigInt::from(2)));
}

/// A deeply nested conjunction is walked on the heap, and the equality at
/// the bottom is still collected.
#[test]
fn deeply_nested_conjunction_walks_on_a_worker_stack() {
    // Stack and depth scale together (1 MiB/200k -> 128 KiB/25k): the
    // ~5 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 25_000;

    let collected = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut manager = TermManager::new();
            let bv8 = manager.sorts.bitvec(8);
            let a = manager.mk_var("a", bv8);
            let b = manager.mk_var("b", bv8);
            let r = manager.mk_var("r", bv8);
            let filler = manager.mk_var("p", manager.sorts.bool_sort);
            let urem = manager.mk_bv_urem(a, b);
            let mut chain = manager.mk_eq(r, urem);
            for _ in 0..DEPTH {
                chain = nested_and(&mut manager, chain, filler);
            }
            let (urem_constraints, _) = collect(&manager, vec![chain]);
            (urem_constraints, r, a, b)
        })
        .expect("spawn worker thread")
        .join()
        .expect("worker thread must return, not abort");

    assert_eq!(collected.0, vec![(collected.1, collected.2, collected.3)]);
}
