//! `tests`: tests for `order`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::theory::Theory;
use nixie_core::ast::TermManager;

/// Build the network for `n` argument wires of `width` bits plus the
/// matching pads, solve, and report the verdict on `out`.
fn network_distinct_truth(n: usize, width: u32, arg_values: &[u64]) -> bool {
    let mut mgr = TermManager::new();
    let mut bv = BvSolver::new();
    let n2 = n.next_power_of_two();
    let bv_sort = mgr.sorts.bitvec(width);
    let mut inputs: Vec<Wire> = Vec::with_capacity(n2);
    for (i, &value) in arg_values.iter().enumerate() {
        let term = mgr.mk_var(&format!("a{i}"), bv_sort);
        let w = bv.new_bv(term, width).clone();
        inputs.push(w.bits.clone());
        // Pin the argument to its value.
        for (j, &bitv) in w.bits.iter().enumerate() {
            let b = (value >> j) & 1 == 1;
            bv.sat
                .add_clause([if b { Lit::pos(bitv) } else { Lit::neg(bitv) }]);
        }
    }
    for i in n..n2 {
        let term = mgr.mk_var(&format!("p{i}"), bv_sort);
        let w = bv.new_bv(term, width).clone();
        inputs.push(w.bits.clone());
    }
    let out = bv.sat.new_var();
    bv.sat.add_clause([Lit::pos(out)]);
    assert!(
        bv.encode_distinct_order_network(out, &inputs),
        "network builder refused n={n} w={width}"
    );
    matches!(bv.check(), Ok(TheoryResult::Sat))
}

/// Semantic reference: pairwise distinctness of the argument values.
fn all_distinct(arg_values: &[u64]) -> bool {
    arg_values
        .iter()
        .enumerate()
        .all(|(i, x)| arg_values.iter().skip(i + 1).all(|y| x != y))
}

/// 0-1 principle, end to end: every 0/1 assignment of up to 8 argument
/// wires (pads free) must make the encoded `out` exactly as satisfiable
/// as pairwise distinctness of the arguments.
#[test]
fn order_network_01_principle_exhaustive() {
    for n in 2..=8usize {
        for mask in 0..(1u64 << n) {
            let args: Vec<u64> = (0..n).map(|i| (mask >> i) & 1).collect();
            let got = network_distinct_truth(n, 1, &args);
            let want = all_distinct(&args);
            assert_eq!(
                got, want,
                "n={n} args={args:?}: encoded {got}, semantic {want}"
            );
        }
    }
}

/// Pads are free: distinct arguments must stay satisfiable for every
/// padding count (the arrangement exists because n2 <= 2^width).
#[test]
fn order_network_pads_never_block_distinct_args() {
    for n in [3usize, 5, 9, 17] {
        let args: Vec<u64> = (0..n as u64).collect();
        assert!(
            network_distinct_truth(n, 8, &args),
            "distinct args of n={n} must be satisfiable"
        );
    }
}

/// Duplicates must refute through the sorted chain for every padding
/// count and several widths.
#[test]
fn order_network_duplicates_refute() {
    for n in [3usize, 5, 9, 17] {
        for w in [2u32, 8, 16] {
            if n > (1usize << w) {
                continue; // pigeonholed shape: the caller gates it out
            }
            let mut args: Vec<u64> = (0..n as u64).collect();
            args[n - 1] = 0; // duplicate of args[0]
            assert!(
                !network_distinct_truth(n, w, &args),
                "duplicate at n={n} w={w} must refute"
            );
        }
    }
}

/// Pigeonhole consistency: n2 > 2^width makes the chain unsatisfiable,
/// which is exactly `distinct`'s truth value there.
#[test]
fn order_network_pigeonholed_domain_is_unsat() {
    // 5 wires of 1 bit: only 2 values exist.
    let args = vec![0u64, 1, 0, 1, 0];
    assert_eq!(network_distinct_truth(5, 1, &args), all_distinct(&args));
    let args = vec![0u64, 1];
    assert_eq!(network_distinct_truth(2, 1, &args), all_distinct(&args));
}

/// Randomised differential at wider widths (constants, powers of two,
/// near-boundary values) against the semantic reference.
#[test]
fn order_network_random_differential() {
    let mut rng: u64 = 0x9E3779B97F4A7C15;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for trial in 0..40 {
        let n = 2 + (next() as usize % 16);
        let width = [2u32, 4, 5, 8, 13, 16][trial % 6];
        // Mirror the caller's pigeonhole gate: `n <= 2^width`.  Beyond
        // it the chain can only be refuted by counting through the
        // network (exponentially hard for CDCL, exactly like the
        // pigeonhole formula), which the real encoding never asks the
        // search to do -- the encoder's finite-domain short-circuit
        // refutes those inputs outright.
        if n > (1usize << width) {
            continue;
        }
        let domain = 1u64 << width.min(16);
        let args: Vec<u64> = (0..n).map(|_| next() % domain).collect();
        let got = network_distinct_truth(n, width, &args);
        let want = all_distinct(&args);
        assert_eq!(
            got, want,
            "trial {trial} n={n} w={width} args={args:?}: {got} vs {want}"
        );
    }
}

/// The identity phases make the free-variable satisfiable side a guided
/// descent: with every wire free, the search should find the identity
/// arrangement with a handful of conflicts, not a thrash.  (Before the
/// propagation-derived phases this shape took 43k decisions at n=9 and
/// 137 s at n=17; the bound here is generous to stay robust under
/// parallel-test load while still catching the regression.)
#[test]
fn order_network_identity_descent_stays_guided() {
    for n in [9usize, 17, 33] {
        let width = 8u32;
        let mut mgr = TermManager::new();
        let mut bv = BvSolver::new();
        let n2 = n.next_power_of_two();
        let bv_sort = mgr.sorts.bitvec(width);
        let mut inputs: Vec<Wire> = Vec::with_capacity(n2);
        for i in 0..n2 {
            let term = mgr.mk_var(&format!("w{i}"), bv_sort);
            let w = bv.new_bv(term, width).clone();
            inputs.push(w.bits.clone());
        }
        let out = bv.sat.new_var();
        bv.sat.add_clause([Lit::pos(out)]);
        assert!(bv.encode_distinct_order_network(out, &inputs));
        let r = bv.check();
        assert!(
            matches!(r, Ok(TheoryResult::Sat)),
            "n={n}: identity-guided solve must be sat"
        );
        let conflicts = bv.sat.stats().conflicts;
        assert!(
            conflicts < 2000,
            "n={n}: identity descent thrashed ({conflicts} conflicts)"
        );
    }
}

/// Probe (scratch, not for landing): one duplicate pair, other wires
/// free, embedded solve -- isolates the network's unsat side.
/// End-to-end dispatch-path test: `assert_formula_true` on a
/// `distinct` term runs the same arm the eager QF_BV dispatch uses
/// (blast, then assert); `check()` solves the embedded instance.
#[test]
fn order_dispatch_free_vars_sat() {
    let mut mgr = TermManager::new();
    let bv_sort = mgr.sorts.bitvec(8);
    let args: Vec<TermId> = (0..40)
        .map(|i| mgr.mk_var(&format!("d{i}"), bv_sort))
        .collect();
    let mut bv = BvSolver::new();
    for &a in &args {
        bv.new_bv(a, 8);
    }
    let distinct = mgr.mk_distinct(args.iter().copied());
    assert!(bv.assert_formula_true(distinct, &mgr));
    assert!(matches!(bv.check(), Ok(TheoryResult::Sat)));
}

/// The equality guard, assert-first direction: an equality already
/// asserted between two arguments must refute the pinned-true network
/// `distinct` without searching through the sort.
#[test]
fn order_dispatch_eq_guard_refutes() {
    let mut mgr = TermManager::new();
    let bv_sort = mgr.sorts.bitvec(8);
    let args: Vec<TermId> = (0..40)
        .map(|i| mgr.mk_var(&format!("d{i}"), bv_sort))
        .collect();
    let mut bv = BvSolver::new();
    for &a in &args {
        bv.new_bv(a, 8);
    }
    // Assert `d0 = d17` first (bit-level, as the dispatch spine does)…
    let eq = mgr.mk_eq(args[0], args[17]);
    assert!(bv.assert_formula_true(eq, &mgr));
    // …then the distinct: the guard refutes on the spot.
    let distinct = mgr.mk_distinct(args.iter().copied());
    assert!(bv.assert_formula_true(distinct, &mgr));
    assert!(matches!(bv.check(), Ok(TheoryResult::Unsat(_))));
}

/// The equality guard, distinct-first direction: a later equality
/// between two arguments of an already-built network refutes it.
#[test]
fn order_dispatch_eq_guard_later_refutes() {
    let mut mgr = TermManager::new();
    let bv_sort = mgr.sorts.bitvec(8);
    let args: Vec<TermId> = (0..40)
        .map(|i| mgr.mk_var(&format!("d{i}"), bv_sort))
        .collect();
    let mut bv = BvSolver::new();
    for &a in &args {
        bv.new_bv(a, 8);
    }
    let distinct = mgr.mk_distinct(args.iter().copied());
    assert!(bv.assert_formula_true(distinct, &mgr));
    let eq = mgr.mk_eq(args[3], args[39]);
    assert!(bv.assert_formula_true(eq, &mgr));
    assert!(matches!(bv.check(), Ok(TheoryResult::Unsat(_))));
}

/// The size cap refuses absurd shapes without building anything.
#[test]
fn order_network_refuses_oversized_shapes() {
    let mut bv = BvSolver::new();
    let n2 = 2048usize;
    let width = 96u32;
    let inputs: Vec<Wire> = (0..n2)
        .map(|_| (0..width).map(|_| bv.sat.new_var()).collect())
        .collect();
    let out = bv.sat.new_var();
    assert!(!bv.encode_distinct_order_network(out, &inputs));
}
