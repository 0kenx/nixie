//! `s8_iterative_tests`: tests for `theory_bv_encode`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn bit_blast_cond_operands(bv: &mut BvSolver, cond: TermId, mgr: &TermManager) -> bool {
    let Some(roots) = condition_bv_operands(cond, mgr) else {
        return false;
    };
    let mut encoded = FxHashSet::default();
    roots
        .into_iter()
        .all(|root| encode_bv_term_recursive(bv, root, mgr, &mut encoded))
}
use nixie_core::ast::TermManager;

/// Nesting depth that would overflow the native stack under the previous
/// recursive walk; the assertion is that the call **returns**.
///
/// This depth and [`SMALL_STACK`] were scaled down together by a factor
/// of 8 (from 60 000 on 1 MiB): what these tests pin is the ~17 bytes of
/// stack per level, which no native frame can fit into, and the
/// `mk_and`-flattening construction below is quadratic in `DEEP`, so the
/// larger pair cost 64x the time and many gigabytes of interner memory
/// for identical detection power.  Never raise one without the other.
const DEEP: usize = 7_500;

/// Worker stack for the deep-nesting tests; see [`DEEP`].
const SMALL_STACK: usize = 1 << 17;

#[test]
fn alternating_bv_ite_and_boolean_comparison_uses_one_heap_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let mut tm = TermManager::new();
            let sort = tm.sorts.bitvec(2);
            let x = tm.mk_var("x", sort);
            let y = tm.mk_var("y", sort);
            let mut root = x;
            for _ in 0..2_000 {
                let condition = tm.mk_bv_ult(root, y);
                root = tm.mk_ite(condition, x, y);
            }
            let mut bv = BvSolver::new();
            let mut encoded = FxHashSet::default();
            encode_bv_term_recursive(&mut bv, root, &tm, &mut encoded)
        })
        .unwrap();
    assert!(handle.join().unwrap());
}

#[test]
fn s8_bit_blast_cond_operands_deep_not_chain_returns() {
    let handle = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let mut tm = TermManager::new();
            let bv8 = tm.sorts.bitvec(8);
            let x = tm.mk_var("x", bv8);
            let y = tm.mk_var("y", bv8);
            let mut cond = tm.mk_eq(x, y);
            for _ in 0..DEEP {
                cond = tm.mk_not(cond);
            }
            let mut bv = BvSolver::new();
            bit_blast_cond_operands(&mut bv, cond, &tm)
        })
        .expect("spawn deep-nesting worker");
    assert_eq!(handle.join().ok(), Some(true));
}

/// Deeply left-nested `and`: the boolean structure is descended
/// iteratively, so this returns instead of aborting the process.
#[test]
fn s8_bit_blast_cond_operands_deep_and_nesting_returns() {
    let handle = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let mut tm = TermManager::new();
            let bv8 = tm.sorts.bitvec(8);
            let x = tm.mk_var("x", bv8);
            let y = tm.mk_var("y", bv8);
            let leaf = tm.mk_eq(x, y);
            let mut cond = leaf;
            for _ in 0..DEEP {
                cond = tm.mk_and(vec![cond, leaf]);
            }
            let mut bv = BvSolver::new();
            bit_blast_cond_operands(&mut bv, cond, &tm)
        })
        .expect("spawn deep-nesting worker");
    assert_eq!(handle.join().ok(), Some(true));
}

/// Semantic pins: the supported fragment still returns `true`, and an
/// unsupported sub-term still fails the whole condition.
#[test]
fn s8_bit_blast_cond_operands_verdicts_preserved() {
    let mut tm = TermManager::new();
    let bv8 = tm.sorts.bitvec(8);
    let bool_sort = tm.sorts.bool_sort;
    let x = tm.mk_var("x", bv8);
    let y = tm.mk_var("y", bv8);
    let eq = tm.mk_eq(x, y);
    let ult = tm.mk_bv_ult(x, y);
    let p = tm.mk_var("p", bool_sort);
    let supported = tm.mk_and(vec![eq, ult, p]);
    let mut bv = BvSolver::new();
    assert!(bit_blast_cond_operands(&mut bv, supported, &tm));

    // An arithmetic comparison is outside the supported condition
    // fragment: the walk must report failure rather than silently succeed.
    let int_sort = tm.sorts.int_sort;
    let i = tm.mk_var("i", int_sort);
    let j = tm.mk_var("j", int_sort);
    let unsupported_leaf = tm.mk_lt(i, j);
    let unsupported = tm.mk_and(vec![eq, unsupported_leaf]);
    let mut bv2 = BvSolver::new();
    assert!(!bit_blast_cond_operands(&mut bv2, unsupported, &tm));
}
