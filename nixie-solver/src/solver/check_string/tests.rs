//! `tests`: tests for `check_string`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::Solver;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use smallvec::smallvec;

/// The two fact sets these tests inspect.
type StringFacts = (FxHashMap<TermId, String>, FxHashMap<TermId, i64>);

/// Run the string collector over `assertions`.
fn collect(manager: &TermManager, assertions: Vec<TermId>) -> StringFacts {
    let mut solver = Solver::new();
    solver.assertions = assertions;
    let mut assignments = FxHashMap::default();
    let mut lengths = FxHashMap::default();
    let mut concats = Vec::new();
    let mut replaces = Vec::new();
    let mut equalities = Vec::new();
    solver.collect_string_constraints(
        manager,
        &mut assignments,
        &mut lengths,
        &mut concats,
        &mut replaces,
        &mut equalities,
    );
    (assignments, lengths)
}

/// The flattened operand list of the one concat equality in `assertions`.
fn concat_operands(manager: &TermManager, assertions: Vec<TermId>) -> Vec<(Vec<TermId>, String)> {
    let mut solver = Solver::new();
    solver.assertions = assertions;
    let mut assignments = FxHashMap::default();
    let mut lengths = FxHashMap::default();
    let mut concats = Vec::new();
    let mut replaces = Vec::new();
    let mut equalities = Vec::new();
    solver.collect_string_constraints(
        manager,
        &mut assignments,
        &mut lengths,
        &mut concats,
        &mut replaces,
        &mut equalities,
    );
    concats
}

/// A two-conjunct `And` the builder cannot flatten into its parent – see
/// `check_dt.rs`'s twin for why `mk_and` will not do.
fn nested_and(manager: &mut TermManager, first: TermId, second: TermId) -> TermId {
    let bool_sort = manager.sorts.bool_sort;
    manager.intern_term(TermKind::And(smallvec![first, second]), bool_sort)
}

/// An asserted `(= x "abc")` pins `x`; the same equality inside one
/// disjunct of an `Or`, or under a `Not`, is conditional and must not be
/// harvested – `(or (= x "short") (= (str.len x) 10))` is satisfiable and
/// the length check would otherwise refute it.
#[test]
fn only_unconditional_equalities_are_collected() {
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let x = manager.mk_var("x", string_sort);
    let abc = manager.mk_string_lit("abc");
    let p = manager.mk_var("p", manager.sorts.bool_sort);
    let equality = manager.mk_eq(x, abc);

    let (assignments, _) = collect(&manager, vec![equality]);
    assert_eq!(assignments.get(&x), Some(&"abc".to_string()));

    let disjunction = manager.mk_or([equality, p]);
    let (assignments, _) = collect(&manager, vec![disjunction]);
    assert!(assignments.is_empty());

    let negated = manager.mk_not(equality);
    let (assignments, _) = collect(&manager, vec![negated]);
    assert!(assignments.is_empty());

    let conjunction = manager.mk_and([equality, p]);
    let (assignments, _) = collect(&manager, vec![conjunction]);
    assert_eq!(assignments.get(&x), Some(&"abc".to_string()));
}

/// Conjuncts are visited left to right, so a later assignment for the same
/// variable overwrites an earlier one.
#[test]
fn later_conjuncts_win_the_assignment_map() {
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let x = manager.mk_var("x", string_sort);
    let first_value = manager.mk_string_lit("first");
    let second_value = manager.mk_string_lit("second");
    let first = manager.mk_eq(x, first_value);
    let second = manager.mk_eq(x, second_value);
    let assertion = nested_and(&mut manager, first, second);

    let (assignments, _) = collect(&manager, vec![assertion]);
    assert_eq!(assignments.get(&x), Some(&"second".to_string()));
}

/// `flatten_concat` yields the operands of a `str.++` tree left to right,
/// whatever shape the tree has.
#[test]
fn concat_operands_come_out_left_to_right() {
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let a = manager.mk_var("a", string_sort);
    let b = manager.mk_var("b", string_sort);
    let c = manager.mk_var("c", string_sort);
    let d = manager.mk_var("d", string_sort);
    // `(str.++ (str.++ a b) (str.++ c d))` – both a left and a right spine.
    let left = manager.mk_str_concat(a, b);
    let right = manager.mk_str_concat(c, d);
    let concat = manager.mk_str_concat(left, right);
    let target = manager.mk_string_lit("abcd");
    let assertion = manager.mk_eq(concat, target);

    let collected = concat_operands(&manager, vec![assertion]);
    assert_eq!(collected, vec![(vec![a, b, c, d], "abcd".to_string())]);
}

/// A `str.++` chain 25 000 deep is flattened on the heap, not the native
/// stack – this is the shape (`(str.++ x1 … xN)` folded into nested binary
/// nodes) that aborted the process before.
#[test]
fn deep_concat_chain_flattens_on_a_worker_stack() {
    // Stack and depth scale together (1 MiB/200k -> 128 KiB/25k): the
    // ~5 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 25_000;

    let operand_count = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut manager = TermManager::new();
            let string_sort = manager.sorts.string_sort();
            let mut chain = manager.mk_var("x0", string_sort);
            for level in 1..=DEPTH {
                let next = manager.mk_var(&format!("x{level}"), string_sort);
                chain = manager.mk_str_concat(chain, next);
            }
            let target = manager.mk_string_lit("abc");
            let assertion = manager.mk_eq(chain, target);
            concat_operands(&manager, vec![assertion])
        })
        .expect("spawn worker thread")
        .join()
        .expect("worker thread must return, not abort");

    assert_eq!(operand_count.len(), 1);
    assert_eq!(operand_count[0].0.len(), DEPTH + 1);
    assert_eq!(operand_count[0].1, "abc");
}

/// A deeply nested conjunction is walked on the heap, and the equality at
/// the bottom is still collected.
#[test]
fn deeply_nested_conjunction_walks_on_a_worker_stack() {
    // Stack and depth scale together (1 MiB/200k -> 128 KiB/25k): the
    // ~5 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 25_000;

    let assignment = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut manager = TermManager::new();
            let string_sort = manager.sorts.string_sort();
            let x = manager.mk_var("x", string_sort);
            let abc = manager.mk_string_lit("abc");
            let filler = manager.mk_var("p", manager.sorts.bool_sort);
            let mut chain = manager.mk_eq(x, abc);
            for _ in 0..DEPTH {
                chain = nested_and(&mut manager, chain, filler);
            }
            let (assignments, _) = collect(&manager, vec![chain]);
            assignments.get(&x).cloned()
        })
        .expect("spawn worker thread")
        .join()
        .expect("worker thread must return, not abort");

    assert_eq!(assignment, Some("abc".to_string()));
}
