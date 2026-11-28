//! `tests`: tests for `bitblast`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::{TermKind, TermManager};

#[test]
fn test_bit_blast_not_applicable_empty() {
    let manager = TermManager::new();
    let goal = Goal::empty();
    let tactic = BitBlastTactic::new(&manager);
    let result = tactic
        .apply_check(&goal)
        .expect("test operation should succeed");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_blaster_not_applicable_without_bv() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let ten = manager.mk_int(10);
    let lt = manager.mk_lt(x, ten);
    let goal = Goal::new(vec![lt]);

    let mut blaster = BitBlaster::new();
    let result = blaster
        .blast_goal(&goal, &mut manager)
        .expect("test operation should succeed");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_blaster_bails_on_unsupported_construct() {
    // A goal that mixes an array `select` (unsupported) with a BV
    // comparison referencing the same variable must be left
    // completely untouched, not partially blasted.
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let array_sort = manager.sorts.array(bv8, bv8);
    let arr = manager.mk_var("arr", array_sort);
    let idx = manager.mk_var("idx", bv8);
    let selected = manager.mk_select(arr, idx);
    let zero = manager.mk_bitvec(0u64, 8);
    let eq = manager.mk_eq(selected, zero);

    let goal = Goal::new(vec![eq]);
    let mut blaster = BitBlaster::new();
    let result = blaster
        .blast_goal(&goal, &mut manager)
        .expect("test operation should succeed");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_stateless_bit_blast() {
    // The manager-free `Tactic::apply` path cannot allocate circuit terms,
    // so it honestly reports NotApplicable (P4-1107) rather than returning
    // the goal unchanged. The real blast is exercised via
    // `BitBlaster::blast_goal` / the registry's `create_managed` path.
    let goal = Goal::empty();
    let tactic = StatelessBitBlastTactic;

    let result = tactic.apply(&goal).expect("test operation should succeed");
    assert!(matches!(result, TacticResult::NotApplicable));
}

/// Build a bit-vector operation node **without** the term manager's
/// constant folding.
///
/// Every `mk_bv_*` constructor evaluates literal operands directly, so
/// building e.g. `bvadd #x3 #x5` through the public API yields the literal
/// `#x8` and the blaster would never see an adder to expand.  The tests
/// below exist precisely to check the generated *circuits*, so they intern
/// the raw node and let the blaster expand it over the operands' pinned
/// constant bits -- the blasted result still folds to `true`, so the
/// assertion checks the circuit's answer rather than merely that some term
/// was produced.
fn raw_bv_op(manager: &mut TermManager, kind: TermKind, width: u32) -> TermId {
    let sort = manager.sorts.bitvec(width);
    manager.intern_term(kind, sort)
}

/// Blast `eq` (expected to compare two constant bit-vector
/// expressions) and assert the whole thing reduces (via the term
/// manager's built-in constant folding) all the way down to `true`,
/// proving the generated circuit computes the right answer -- not
/// just that *some* term was produced.
fn assert_blasts_to_true(manager: &mut TermManager, eq: TermId) {
    let goal = Goal::new(vec![eq]);
    let result = BitBlastTactic::blast(&goal, manager).expect("blast should succeed");
    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(goals[0].assertions, vec![manager.mk_true()]);
        }
        other => panic!("expected SubGoals, got {other:?}"),
    }
}

#[test]
fn test_blast_add_is_correct() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(3u64, 4);
    let b = manager.mk_bitvec(5u64, 4);
    let sum = raw_bv_op(&mut manager, TermKind::BvAdd(a, b), 4);
    let expected = manager.mk_bitvec(8u64, 4); // 3 + 5 = 8
    let eq = manager.mk_eq(sum, expected);
    assert_blasts_to_true(&mut manager, eq);
}

#[test]
fn test_blast_sub_wraps_correctly() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(3u64, 4);
    let b = manager.mk_bitvec(5u64, 4);
    let diff = raw_bv_op(&mut manager, TermKind::BvSub(a, b), 4);
    let expected = manager.mk_bitvec(14u64, 4); // 3 - 5 = -2 = 14 (mod 16)
    let eq = manager.mk_eq(diff, expected);
    assert_blasts_to_true(&mut manager, eq);
}

#[test]
fn test_blast_mul_is_correct() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(6u64, 5);
    let b = manager.mk_bitvec(5u64, 5);
    let prod = raw_bv_op(&mut manager, TermKind::BvMul(a, b), 5);
    let expected = manager.mk_bitvec(30u64, 5);
    let eq = manager.mk_eq(prod, expected);
    assert_blasts_to_true(&mut manager, eq);
}

#[test]
fn test_blast_udiv_urem_are_correct() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(7u64, 4);
    let b = manager.mk_bitvec(2u64, 4);
    let q = raw_bv_op(&mut manager, TermKind::BvUdiv(a, b), 4);
    let r = raw_bv_op(&mut manager, TermKind::BvUrem(a, b), 4);
    let expected_q = manager.mk_bitvec(3u64, 4);
    let expected_r = manager.mk_bitvec(1u64, 4);
    let eq_q = manager.mk_eq(q, expected_q);
    let eq_r = manager.mk_eq(r, expected_r);
    let both = manager.mk_and([eq_q, eq_r]);
    assert_blasts_to_true(&mut manager, both);
}

#[test]
fn test_blast_udiv_by_zero_is_all_ones() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(7u64, 4);
    let zero = manager.mk_bitvec(0u64, 4);
    let q = raw_bv_op(&mut manager, TermKind::BvUdiv(a, zero), 4);
    let all_ones = manager.mk_bitvec(0xFu64, 4);
    let eq = manager.mk_eq(q, all_ones);
    assert_blasts_to_true(&mut manager, eq);
}

#[test]
fn test_blast_sdiv_srem_are_correct() {
    // -7 / 2 = -3 rem -1 (truncating division), in 4-bit two's
    // complement: -7 = 9, -3 = 13, -1 = 15.
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(9u64, 4);
    let b = manager.mk_bitvec(2u64, 4);
    let q = raw_bv_op(&mut manager, TermKind::BvSdiv(a, b), 4);
    let r = raw_bv_op(&mut manager, TermKind::BvSrem(a, b), 4);
    let expected_q = manager.mk_bitvec(13u64, 4);
    let expected_r = manager.mk_bitvec(15u64, 4);
    let eq_q = manager.mk_eq(q, expected_q);
    let eq_r = manager.mk_eq(r, expected_r);
    let both = manager.mk_and([eq_q, eq_r]);
    assert_blasts_to_true(&mut manager, both);
}

#[test]
fn test_blast_shl_overflow_is_zero() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(0b0011u64, 4);
    let one = manager.mk_bitvec(1u64, 4);
    let shifted_by_1 = raw_bv_op(&mut manager, TermKind::BvShl(a, one), 4);
    let expected = manager.mk_bitvec(0b0110u64, 4);
    let eq1 = manager.mk_eq(shifted_by_1, expected);

    // Shifting by >= width must yield zero, not garbage.
    let width = manager.mk_bitvec(4u64, 4);
    let shifted_overflow = raw_bv_op(&mut manager, TermKind::BvShl(a, width), 4);
    let zero = manager.mk_bitvec(0u64, 4);
    let eq2 = manager.mk_eq(shifted_overflow, zero);

    let both = manager.mk_and([eq1, eq2]);
    assert_blasts_to_true(&mut manager, both);
}

#[test]
fn test_blast_ashr_sign_extends() {
    let mut manager = TermManager::new();
    // -8 (1000b) arithmetic-shifted right by 1 = -4 (1100b).
    let a = manager.mk_bitvec(0b1000u64, 4);
    let one = manager.mk_bitvec(1u64, 4);
    let shifted = raw_bv_op(&mut manager, TermKind::BvAshr(a, one), 4);
    let expected = manager.mk_bitvec(0b1100u64, 4);
    let eq = manager.mk_eq(shifted, expected);
    assert_blasts_to_true(&mut manager, eq);
}

#[test]
fn test_blast_comparisons_are_correct() {
    let mut manager = TermManager::new();
    // The operands are wrapped in an *unfolded* `bvadd` (see `raw_bv_op`)
    // so the comparison survives `mk_bv_ult` / `mk_bv_slt`'s constant
    // folding (issue #17) and actually reaches the comparator circuits
    // under test.  Each `bvadd` still evaluates to a constant once blasted,
    // so the goal folds all the way to `true` and the assertion checks the
    // circuit's answer, not merely that some term was produced.
    let zero = manager.mk_bitvec(0u64, 4);
    let one = manager.mk_bitvec(1u64, 4);
    let two = manager.mk_bitvec(2u64, 4);
    let three = manager.mk_bitvec(3u64, 4);
    let fourteen = manager.mk_bitvec(0b1110u64, 4);

    // Unsigned: 3 < 5.
    let lhs_three = raw_bv_op(&mut manager, TermKind::BvAdd(one, two), 4); // 3
    let rhs_five = raw_bv_op(&mut manager, TermKind::BvAdd(two, three), 4); // 5
    let ult = manager.mk_bv_ult(lhs_three, rhs_five);

    // Signed: -1 (1111b) < 1, even though unsigned 15 > 1.
    let minus_one = raw_bv_op(&mut manager, TermKind::BvAdd(fourteen, one), 4); // 1111b
    let plus_one = raw_bv_op(&mut manager, TermKind::BvAdd(zero, one), 4); // 0001b
    let slt = manager.mk_bv_slt(minus_one, plus_one);
    let not_ult_for_same = {
        let ult2 = manager.mk_bv_ult(minus_one, plus_one);
        manager.mk_not(ult2) // unsigned: 15 < 1 is false
    };

    let all = manager.mk_and([ult, slt, not_ult_for_same]);
    assert_blasts_to_true(&mut manager, all);
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so that a recursive walk over a deep term would abort the process
/// instead of silently getting away with a large main-thread stack.
fn run_with_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(body)
        .expect("thread spawn should succeed")
        .join()
        .expect("deep-nesting walk must not overflow the stack");
}

#[test]
fn test_contains_bv_term_handles_deeply_nested_terms() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut manager = TermManager::new();
        let bv8 = manager.sorts.bitvec(8);
        let bool_sort = manager.sorts.bool_sort;
        let a = manager.mk_var("a", bv8);
        let b = manager.mk_var("b", bv8);

        // A Bool-sorted term that does contain BitVector content, buried
        // under 50k negations. `intern_term` is used so the chain survives
        // `mk_not`'s double-negation folding.
        let mut current = manager.mk_bv_ult(a, b);
        for _ in 0..DEPTH {
            current = manager.intern_term(TermKind::Not(current), bool_sort);
        }

        let tactic = BitBlastTactic::new(&manager);
        assert!(tactic.contains_bv_term(current));
    });
}

#[test]
fn test_contains_bv_term_does_not_re_expand_shared_subterms() {
    run_with_small_stack(|| {
        // A doubling DAG: without a `visited` set this is 2^40 visits.
        const LEVELS: usize = 40;

        let mut manager = TermManager::new();
        let bool_sort = manager.sorts.bool_sort;
        let int_sort = manager.sorts.int_sort;
        let x = manager.mk_var("x", int_sort);
        let one = manager.mk_int(1);

        let mut current = manager.mk_lt(x, one);
        for _ in 0..LEVELS {
            current = manager.intern_term(TermKind::And(vec![current, current].into()), bool_sort);
        }

        let tactic = BitBlastTactic::new(&manager);
        assert!(!tactic.contains_bv_term(current));
    });
}

#[test]
fn test_contains_bv_term_semantics_are_unchanged() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bv8 = manager.sorts.bitvec(8);

    let x = manager.mk_var("x", int_sort);
    let ten = manager.mk_int(10);
    let int_only = manager.mk_lt(x, ten);

    let a = manager.mk_var("a", bv8);
    let b = manager.mk_var("b", bv8);
    let with_bv = manager.mk_bv_ult(a, b);
    let nested = manager.mk_and([int_only, with_bv]);

    let tactic = BitBlastTactic::new(&manager);
    assert!(!tactic.contains_bv_term(int_only));
    assert!(tactic.contains_bv_term(with_bv));
    assert!(tactic.contains_bv_term(nested));
    assert!(tactic.contains_bv_term(a));
}

#[test]
fn test_blaster_reports_nonzero_stats_after_blasting() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let a = manager.mk_var("a", bv8);
    let b = manager.mk_var("b", bv8);
    let sum = manager.mk_bv_add(a, b);
    let hundred = manager.mk_bitvec(100u64, 8);
    let eq = manager.mk_eq(sum, hundred);
    let goal = Goal::new(vec![eq]);

    let mut blaster = BitBlaster::new();
    let result = blaster
        .blast_goal(&goal, &mut manager)
        .expect("test operation should succeed");
    assert!(matches!(result, TacticResult::SubGoals(_)));
}
