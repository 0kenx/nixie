//! Unit tests for the bit-blasting bit-vector solver.
//!
//! Split out of `solver.rs` to keep that file under the 2000-line policy.

use super::*;

#[test]
fn deep_asserted_negations_use_a_polarity_stack() {
    use nixie_core::ast::{TermKind, TermManager};
    let mut m = TermManager::new();
    let mut root = m.true_id;
    for _ in 0..20_000 {
        root = m.intern_term(TermKind::Not(root), m.sorts.bool_sort);
    }
    let mut even = BvSolver::new();
    assert!(even.assert_formula_true(root, &m));
    assert!(matches!(
        even.check().expect("even check"),
        TheoryResult::Sat
    ));
    root = m.intern_term(TermKind::Not(root), m.sorts.bool_sort);
    let mut odd = BvSolver::new();
    assert!(odd.assert_formula_true(root, &m));
    assert!(matches!(
        odd.check().expect("odd check"),
        TheoryResult::Unsat(_)
    ));
}

#[test]
fn assertion_visit_memo_distinguishes_polarities() {
    use nixie_core::ast::TermManager;
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.bool_sort);
    let nx = m.mk_not(x);
    let both = m.mk_and(vec![x, nx]);
    let mut solver = BvSolver::new();
    assert!(solver.assert_formula_true(both, &m));
    assert!(matches!(
        solver.check().expect("check"),
        TheoryResult::Unsat(_)
    ));
}

/// Regression (theories-bv, 811-line solver.rs refactor): a genuinely
/// satisfiable 8-bit multiplication + disjunction pattern must not return
/// a false `Unsat` after an earlier probe has run on the same solver.
///
/// Root cause: lazy hyper-binary resolution injected derived binary clauses
/// into the SAT database mid-`solve()`; those clauses were *not* tracked in
/// the learned-clause list, so `check()`'s per-probe `forget_learned_since`
/// cleanup (and the enclosing `pop()`) could not remove them. Left behind,
/// such a clause – implicitly resting on a since-retracted level-0 decision
/// installed by `assert_const` – spuriously forced `Unsat` on the next
/// probe. `embedded_sat_config()` now disables that heuristic (and
/// inprocessing) so the incremental cleanup contract stays exact.
///
/// Drives the same `a = x*3 ∧ a ≠ x ∧ (a = x ∨ a = 7)` disjunction as the
/// `nixie-solver` integration test `bv_mul_aux_disjunction_const_is_sat_8bit`
/// via explicit `push`/`check`/`pop` branches: branch `a = x` is UNSAT, the
/// following branch `a = 7` is SAT (e.g. x=173: 173*3 = 519 ≡ 7 mod 256).
fn run_mul_disjunction_branches(width: u32) -> (TheoryResult, TheoryResult) {
    let mut solver = BvSolver::new();
    let x = TermId::new(1);
    let three = TermId::new(2);
    let a = TermId::new(3);
    let seven = TermId::new(4);
    solver.new_bv(x, width);
    solver.assert_const(three, 3, width);
    solver.bv_mul(a, x, three);
    solver.assert_neq(a, x);

    // Disjunct 1: a = x  (=> UNSAT: x*3 = x with x != x is impossible).
    solver.push();
    solver.assert_eq(a, x);
    let r1 = solver.check().expect("check should succeed");
    solver.pop();

    // Disjunct 2: a = 7  (=> SAT, and must NOT be poisoned by disjunct 1).
    solver.push();
    solver.new_bv(seven, width);
    solver.assert_const(seven, 7, width);
    solver.assert_eq(a, seven);
    let r2 = solver.check().expect("check should succeed");
    solver.pop();
    (r1, r2)
}

#[test]
fn bv_mul_disjunction_incremental_stays_sat_4bit() {
    let (r1, r2) = run_mul_disjunction_branches(4);
    assert!(matches!(r1, TheoryResult::Unsat(_)), "a=x branch {r1:?}");
    assert!(matches!(r2, TheoryResult::Sat), "a=7 branch {r2:?}");
}

#[test]
fn bv_mul_disjunction_incremental_stays_sat_8bit() {
    let (r1, r2) = run_mul_disjunction_branches(8);
    assert!(matches!(r1, TheoryResult::Unsat(_)), "a=x branch {r1:?}");
    assert!(matches!(r2, TheoryResult::Sat), "a=7 branch {r2:?}");
}

/// The embedded search's counters are kept for a report, beside the budget's
/// allowance, and survive the reset that zeroes the embedded solver's own
/// statistics. The cell is a factoring one the engine has to search: `x * y =
/// 221` with `1 < x < y < 14` over 16 bits has no solution (221 is 13 * 17).
#[test]
fn the_embedded_searchs_counters_are_kept_and_survive_a_reset() {
    let mut solver = BvSolver::new();
    let (x, y, product, target, one, bound) = (
        TermId::new(1),
        TermId::new(2),
        TermId::new(3),
        TermId::new(4),
        TermId::new(5),
        TermId::new(6),
    );
    solver.new_bv(x, 16);
    solver.new_bv(y, 16);
    solver.bv_mul(product, x, y);
    solver.assert_const(target, 221, 16);
    solver.assert_eq(product, target);
    solver.assert_const(one, 1, 16);
    solver.assert_ult(one, x);
    solver.assert_ult(x, y);
    solver.assert_const(bound, 14, 16);
    solver.assert_ult(y, bound);
    let r = solver.check().expect("check should succeed");
    assert!(matches!(r, TheoryResult::Unsat(_)), "got {r:?}");
    let embedded = solver.embedded_stats();
    assert!(
        embedded.conflicts > 0 && embedded.decisions > 0,
        "the refutation searched: {embedded:?}"
    );
    let own = solver.sat.stats();
    assert_eq!(
        (
            embedded.conflicts,
            embedded.decisions,
            embedded.propagations,
            embedded.restarts
        ),
        (own.conflicts, own.decisions, own.propagations, own.restarts),
        "after one check the ledger is the embedded solver's own count"
    );
    // The owning solver resets the engine once per check and again on every
    // repair round, which zeroes its statistics; the ledger is the owner's
    // record of the run and keeps what was searched.
    solver.reset();
    assert_eq!(solver.sat.stats().conflicts, 0);
    assert_eq!(
        solver.embedded_stats(),
        embedded,
        "the ledger outlives the reset"
    );
}

#[test]
fn bv_mul_disjunction_single_check_is_sat_8bit() {
    // The same pattern collapsed into one probe: a = x*3, a != x, a = 7.
    // SAT with x=173 (173*3 = 519 ≡ 7 mod 256, and 7 != 173).
    let mut solver = BvSolver::new();
    let x = TermId::new(1);
    let three = TermId::new(2);
    let a = TermId::new(3);
    solver.new_bv(x, 8);
    solver.assert_const(three, 3, 8);
    solver.bv_mul(a, x, three);
    solver.assert_neq(a, x);
    solver.assert_const(a, 7, 8);
    let r = solver.check().expect("check should succeed");
    assert!(matches!(r, TheoryResult::Sat), "got {r:?}");
}

#[test]
fn test_bv_eq() {
    let mut solver = BvSolver::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    solver.new_bv(a, 8);
    solver.new_bv(b, 8);

    // a = 42
    solver.assert_const(a, 42, 8);

    // a = b
    solver.assert_eq(a, b);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));

    // b should be 42
    assert_eq!(solver.get_value(b), Some(42));
}

#[test]
fn test_bv_neq() {
    let mut solver = BvSolver::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    solver.new_bv(a, 4);
    solver.new_bv(b, 4);

    // a = 5
    solver.assert_const(a, 5, 4);
    // b = 5
    solver.assert_const(b, 5, 4);
    // a != b (contradiction)
    solver.assert_neq(a, b);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

// Audit regression (theories-bv): `BvSolver::check()` could return a
// false `Unsat` for a genuinely satisfiable "inverse" bit-vector
// constraint (fixed dividend/quotient, free divisor) because its own
// first internal `solve()` call could hit an unsound learned clause
// (resolved through a bare, clause-less level-0 decision literal
// installed by `assert_const`). `check()` now re-verifies an `Unsat`
// verdict by discarding this probe's learned clauses and retrying once
// before trusting it. This was previously worked around at the test
// level by `#[ignore]`ing `test_bv10_udiv` in `tests/test_bv10.rs`.
#[test]
fn audit_check_recovers_from_first_attempt_false_unsat() {
    let mut solver = BvSolver::new();
    let width = 8u32;

    let dividend = TermId::new(1);
    let divisor = TermId::new(2);
    let quotient = TermId::new(3);
    let result = TermId::new(4);

    solver.new_bv(dividend, width);
    solver.new_bv(divisor, width);
    solver.new_bv(quotient, width);
    solver.new_bv(result, width);

    solver.assert_const(dividend, 100, width);
    solver.assert_const(quotient, 5, width);
    solver.bv_udiv(result, dividend, divisor);
    solver.assert_eq(result, quotient);

    let outcome = solver.check().expect("check should succeed");
    assert!(
        matches!(outcome, TheoryResult::Sat),
        "100 / divisor = 5 is satisfiable (e.g. divisor in 17..=20); got {outcome:?}"
    );

    let d = solver
        .get_value(divisor)
        .expect("divisor should have a value");
    assert_eq!(100 / d, 5, "witness divisor {d} must satisfy 100/d = 5");
}

// Audit regression (theories-bv): `get_value` computed `1u64 << i` for
// every bit index, which panics (debug) or silently wraps to a wrong
// value (release) once a bit-vector is wider than 64 bits. It must now
// honestly report "unavailable" (`None`) instead, while a new
// `get_value_big` correctly returns the full-width value.
#[test]
fn get_value_returns_none_for_width_over_64_get_value_big_is_correct() {
    let mut solver = BvSolver::new();
    let a = TermId::new(1);

    solver.new_bv(a, 100);
    // Manually force bit 0 and bit 99 true, everything else false --
    // exercises the exact `i >= 64` shift that used to panic/wrap.
    let bv = solver
        .slb(a)
        .cloned()
        .expect("bv var must exist after new_bv");
    for (i, &var) in bv.bits.iter().enumerate() {
        if i == 0 || i == 99 {
            solver.sat.add_clause([Lit::pos(var)]);
        } else {
            solver.sat.add_clause([Lit::neg(var)]);
        }
    }

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));

    assert_eq!(
        solver.get_value(a),
        None,
        "get_value must honestly report unavailable for width > 64, not panic or wrap"
    );

    let mut expected = BigUint::ZERO;
    expected.set_bit(0, true);
    expected.set_bit(99, true);
    assert_eq!(
        solver.get_value_big(a),
        Some(expected),
        "get_value_big must return the correct full-width value"
    );
}

// Audit regression (theories-bv): `extract_model_equalities` (used for
// Nelson-Oppen model-based equality sharing) keyed its value map by
// `u64`, computed via the same panicking/wrapping `1u64 << i` shift for
// bit-vectors wider than 64 bits. It must now correctly detect equal
// wide values via a `BigUint`-keyed map instead.
#[test]
fn extract_model_equalities_handles_width_over_64() {
    let mut solver = BvSolver::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    solver.new_bv(a, 70);
    solver.new_bv(b, 70);

    // Force both `a` and `b` to the same 70-bit value (bit 69 set).
    for &term in &[a, b] {
        let bv = solver
            .slb(term)
            .cloned()
            .expect("bv var must exist after new_bv");
        for (i, &var) in bv.bits.iter().enumerate() {
            if i == 69 {
                solver.sat.add_clause([Lit::pos(var)]);
            } else {
                solver.sat.add_clause([Lit::neg(var)]);
            }
        }
    }

    assert!(matches!(solver.check().expect("check"), TheoryResult::Sat));

    // Must not panic (previously `1u64 << 69` would panic in debug /
    // silently wrap -- and possibly corrupt equality detection -- in
    // release).
    solver.extract_model_equalities();

    let shared = solver.get_shared_equalities();
    assert_eq!(
        shared.len(),
        1,
        "a and b share the same 70-bit value and must be reported equal"
    );
}

// ========  ========
// Wide-constant pinning
// ========  ========

/// `assert_const_big` must pin every bit of a value wider than 64 bits.
///
/// `assert_const` used to shift the value by the bit index, so a width-128
/// constant both aborted in debug builds (`shift >= 64`) and pinned the low
/// limb repeated across every limb in release ones.  The model read back here
/// is the exact constant, high limb included.
#[test]
fn assert_const_big_pins_every_bit_at_width_128() {
    let mut solver = BvSolver::new();
    let x = TermId::new(1);

    // 2^64 + 5: one bit in each limb, so a low-limb-only pin is detectable.
    let mut value = BigUint::ZERO;
    value.set_bit(64, true);
    value.set_bit(0, true);
    value.set_bit(2, true);

    assert!(solver.assert_const_big(x, &value, 128));
    assert!(matches!(
        solver.check().expect("check must succeed"),
        TheoryResult::Sat
    ));
    assert_eq!(solver.get_value_big(x), Some(value));
}

/// A `u64`-valued constant asserted at a width above 64 must zero-extend, not
/// repeat its limb.
#[test]
fn assert_const_zero_extends_above_64_bits() {
    let mut solver = BvSolver::new();
    let x = TermId::new(1);

    assert!(solver.assert_const(x, 5, 96));
    assert!(matches!(
        solver.check().expect("check must succeed"),
        TheoryResult::Sat
    ));
    assert_eq!(solver.get_value_big(x), Some(BigUint::from(5u32)));
}

/// Bits of the literal at or above the declared width are read modulo
/// `2^width`, exactly as SMT-LIB reads an out-of-range numeral.
#[test]
fn assert_const_big_truncates_to_declared_width() {
    let mut solver = BvSolver::new();
    let x = TermId::new(1);

    let mut value = BigUint::ZERO;
    value.set_bit(70, true);
    value.set_bit(3, true);

    assert!(solver.assert_const_big(x, &value, 8));
    assert!(matches!(
        solver.check().expect("check must succeed"),
        TheoryResult::Sat
    ));
    assert_eq!(solver.get_value(x), Some(0b0000_1000));
}

/// Pinning a constant at a width the term does not have changes nothing and
/// says so, instead of indexing past the end of the existing bit-vector.
#[test]
fn assert_const_reports_width_mismatch() {
    let mut solver = BvSolver::new();
    let x = TermId::new(1);
    solver.new_bv(x, 8);

    assert!(!solver.assert_const(x, 1, 16));
    assert!(solver.assert_const(x, 1, 8));
}

// ========  ========
// Width mismatch is reported, never asserted
// ========  ========

/// Every binary encoding must answer `false` for operands of different widths.
///
/// These used to be `assert_eq!(va.width, vb.width)`, so a mixed-width term –
/// which the term builder still accepts for `(bvadd x8 y16)` – aborted the
/// whole process instead of being reported as unencodable.
#[test]
fn binary_ops_report_width_mismatch_instead_of_aborting() {
    let mut solver = BvSolver::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let r = TermId::new(3);
    solver.new_bv(a, 8);
    solver.new_bv(b, 16);

    assert!(!solver.bv_add(r, a, b));
    assert!(!solver.bv_sub(r, a, b));
    assert!(!solver.bv_mul(r, a, b));
    assert!(!solver.bv_and(r, a, b));
    assert!(!solver.bv_or(r, a, b));
    assert!(!solver.bv_xor(r, a, b));
    assert!(!solver.bv_udiv(r, a, b));
    assert!(!solver.bv_sdiv(r, a, b));
    assert!(!solver.bv_urem(r, a, b));
    assert!(!solver.bv_srem(r, a, b));
    assert!(!solver.bv_shl(r, a, b));
    assert!(!solver.bv_lshr(r, a, b));
    assert!(!solver.bv_ashr(r, a, b));
    assert!(!solver.assert_eq(a, b));
    assert!(!solver.assert_neq(a, b));
    assert!(!solver.assert_ult(a, b));
    assert!(!solver.assert_ule(a, b));
    assert!(!solver.assert_slt(a, b));
    assert!(!solver.assert_sle(a, b));

    // Nothing was encoded for the mismatched pair.
    assert!(solver.get_bv(r).is_none());
}

/// The equal-width path still encodes and still reports success, so the honest
/// `false` above is not a blanket refusal.
#[test]
fn binary_ops_still_encode_at_equal_widths() {
    let mut solver = BvSolver::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let r = TermId::new(3);
    solver.new_bv(a, 8);
    solver.new_bv(b, 8);

    assert!(solver.bv_add(r, a, b));
    assert!(solver.assert_eq(a, b));
    assert!(solver.assert_ule(a, b));
    assert!(solver.get_bv(r).is_some());
}

/// An extraction whose range escapes the source vector is malformed; it must
/// be reported, not asserted.
#[test]
fn extract_reports_out_of_range_instead_of_aborting() {
    let mut solver = BvSolver::new();
    let a = TermId::new(1);
    let r = TermId::new(2);
    solver.new_bv(a, 8);

    assert!(!solver.extract(r, a, 8, 0), "high bit is past the source");
    assert!(!solver.extract(r, a, 2, 5), "low above high is not a range");
    assert!(solver.extract(r, a, 5, 2));
}

#[test]
fn lshr_const64_forces_zero_high_bits() {
    // nlzbs128 false-sat probe: x free, amount pinned to constant 64,
    // x pinned to 0 -> every result bit of lshr must be forced FALSE.
    // A satisfiable forcing of a high result bit = under-constrained blast.
    for &(w, k) in &[(128u32, 64u32), (128, 96), (64, 32), (96, 48)] {
        let mut bv = super::BvSolver::new();
        let x = nixie_core::ast::TermId::new(6);
        let amt = nixie_core::ast::TermId::new(4);
        let res = nixie_core::ast::TermId::new(7);
        bv.new_bv(x, w);
        bv.new_bv(amt, w);
        assert!(bv.bv_lshr(res, x, amt));
        let xb = bv.get_bv(x).unwrap().clone();
        let ab = bv.get_bv(amt).unwrap().clone();
        let rb = bv.get_bv(res).unwrap().clone();
        // pin x = 0 and amount = k (bit i of k)
        for i in 0..w as usize {
            bv.pin_for_test(xb.bits[i], false);
            let bit = i < 32 && (k >> i) & 1 == 1;
            bv.pin_for_test(ab.bits[i], bit);
        }
        for i in 0..w as usize {
            let expected = i + (k as usize) < w as usize;
            if !expected {
                // forcing result bit i true must be UNSAT
                bv.pin_for_test(rb.bits[i], true);
                let r = bv.check_embedded_for_test();
                assert_ne!(
                    r,
                    nixie_sat::SolverResult::Sat,
                    "lshr w={w} k={k}: result bit {i} should be forced 0 but SAT survives"
                );
                bv.unpin_for_test(rb.bits[i]);
            }
        }
    }
}

/// nlzbs128 false-sat regression: `bvsub` at width > 64 must encode
/// `a − b = a + ~b + 1` **exactly** – the u64 shift wrap in
/// `encode_add_const` used to add a spurious `2^64`, so wide subtractions
/// computed a different function (agent/memory/handoffs/2026-09-09-bv-false-sat.md).
#[test]
fn bvsub_wide_matches_exact_semantics() {
    // (a, b) samples exercising low/high bit interactions at width 128.
    let samples: &[(u128, u128)] = &[
        (0, 1),         // borrow through all bits
        (u128::MAX, 1), // 0xFF..FE
        (
            0x1234_5678_9ABC_DEF0_0000_0000_0000_0001,
            0xFFFF_FFFF_FFFF_FFFF,
        ),
        (1u128 << 100, 1),      // high bit minus low
        (u128::MAX, u128::MAX), // zero
    ];
    for &(av, bv) in samples {
        let mut solver = super::BvSolver::new();
        let a = nixie_core::ast::TermId::new(1);
        let b = nixie_core::ast::TermId::new(2);
        let r = nixie_core::ast::TermId::new(3);
        solver.new_bv(a, 128);
        solver.new_bv(b, 128);
        assert!(solver.bv_sub(r, a, b));
        let rb = solver.get_bv(r).unwrap().clone();
        let ab = solver.get_bv(a).unwrap().clone();
        let bb = solver.get_bv(b).unwrap().clone();
        for i in 0..128u32 {
            solver.pin_for_test(ab.bits[i as usize], (av >> i) & 1 == 1);
            solver.pin_for_test(bb.bits[i as usize], (bv >> i) & 1 == 1);
        }
        let exact = av.wrapping_sub(bv);
        // Every result bit must be FORCED to its exact value: forcing the
        // wrong polarity must be UNSAT.
        for i in 0..128u32 {
            let want = (exact >> i) & 1 == 1;
            solver.pin_for_test(rb.bits[i as usize], !want);
            let res = solver.check_embedded_for_test();
            assert_ne!(
                res,
                nixie_sat::SolverResult::Sat,
                "bvsub(0x{av:x}, 0x{bv:x}) w=128: bit {i} not forced to {want}"
            );
        }
    }
}

/// Constant-flow results (unified mode): an operation over constant operands
/// must install the *reserved* constant variables as the result bits, not
/// fresh variables pinned by units.  This is the propagation chain Z3's
/// bit-blaster gets from building through its hash-consed rewriting layer:
/// with it, `bvadd(2, 3)`'s consumer sees constant bits and folds; without
/// it, every consumer of the result sees an opaque pinned variable and the
/// chain dies at the first operation.
#[test]
fn unified_const_results_flow_as_reserved_constants() {
    use nixie_sat::Solver as SatSolver;
    let mut bv = super::BvSolver::new();
    bv.enable_const_flow_for_test();
    bv.enter_unified();
    let mut sat = SatSolver::new();
    let two = nixie_core::ast::TermId::new(1);
    let three = nixie_core::ast::TermId::new(2);
    let five = nixie_core::ast::TermId::new(3);
    bv.build_with(&mut sat, |bv| {
        assert!(bv.define_const_big(two, &BigUint::from(2_u64), 8));
        assert!(bv.define_const_big(three, &BigUint::from(3_u64), 8));
        assert!(bv.bv_add(five, two, three));
    });
    // Every bit of the sum must be a reserved constant (5 = 0b101).
    let bits = bv.debug_bits(five).expect("sum must be blasted").to_vec();
    assert_eq!(bits.len(), 8);
    for (i, bit) in bits.iter().enumerate() {
        let want = (5u64 >> i) & 1 == 1;
        assert_eq!(
            bv.const_bit_value(*bit),
            Some(want),
            "bit {i} of 2+3 must be the reserved constant {want}"
        );
    }
}

/// The same chain through a subtraction and a bitwise op, checked against
/// exact arithmetic – the semantics must be untouched by the canonicalization.
#[test]
fn unified_const_chain_preserves_semantics() {
    use nixie_sat::Solver as SatSolver;
    // (0xF0 - 0x23) & 0x23 = 0xCD & 0x23 = 0x01: the core must accept the
    // correct constant and refute a neighbouring one.
    let build = |claim: u64| {
        let (a, b, s, m, k) = (
            nixie_core::ast::TermId::new(11),
            nixie_core::ast::TermId::new(12),
            nixie_core::ast::TermId::new(13),
            nixie_core::ast::TermId::new(14),
            nixie_core::ast::TermId::new(15),
        );
        let mut bv = super::BvSolver::new();
        bv.enable_const_flow_for_test();
        bv.enter_unified();
        let mut sat = SatSolver::new();
        bv.build_with(&mut sat, |bv| {
            assert!(bv.define_const_big(a, &BigUint::from(0xF0_u64), 8));
            assert!(bv.define_const_big(b, &BigUint::from(0x23_u64), 8));
            assert!(bv.bv_sub(s, a, b));
            assert!(bv.bv_and(m, s, b));
            assert!(bv.define_const_big(k, &BigUint::from(claim), 8));
            assert!(bv.assert_eq(m, k));
        });
        let mut dummy = SatSolver::new();
        core::mem::swap(&mut sat, &mut dummy);
        dummy.solve()
    };
    assert_eq!(build(0x01), nixie_sat::SolverResult::Sat);
    assert_eq!(build(0x02), nixie_sat::SolverResult::Unsat);
}

/// Embedded (lazy) path must be untouched: constant operation results stay
/// fresh pinned variables there, exactly as before the change (the pins are
/// scoped to the embedded assertion level and must not be canonicalized).
#[test]
fn embedded_const_results_stay_pinned_variables() {
    let mut bv = super::BvSolver::new();
    let two = nixie_core::ast::TermId::new(1);
    let three = nixie_core::ast::TermId::new(2);
    let five = nixie_core::ast::TermId::new(3);
    assert!(bv.assert_const(two, 2, 8));
    assert!(bv.assert_const(three, 3, 8));
    assert!(bv.bv_add(five, two, three));
    // Bits exist as *pinned fresh variables* – not the reserved constants –
    // and the embedded solver agrees the sum is exactly 5: asserting 6
    // instead is unsat.
    let bits = bv.debug_bits(five).expect("sum must be blasted").to_vec();
    assert!(bits.iter().all(|b| bv.const_bit_value(*b).is_none()));
    let six = nixie_core::ast::TermId::new(4);
    assert!(bv.assert_const(six, 6, 8));
    assert!(
        !bv.assert_eq(five, six) || {
            // assert_eq returns true after emitting the (refuting) clauses; the
            // contradiction must show up at the next check.
            matches!(bv.check_embedded_for_test(), nixie_sat::SolverResult::Unsat)
        }
    );
}

/// A constant shift amount over a constant value collapses through the
/// signal-level barrel shifter: `0x80 >>l 4` is the constant `0x08`, and the
/// overshift case (`>> 12` at width 8) is the constant 0.
#[test]
fn unified_const_shift_collapses_to_constants() {
    use nixie_sat::Solver as SatSolver;
    let mut bv = super::BvSolver::new();
    bv.enable_const_flow_for_test();
    bv.enter_unified();
    let mut sat = SatSolver::new();
    let val = nixie_core::ast::TermId::new(1);
    let amt = nixie_core::ast::TermId::new(2);
    let res = nixie_core::ast::TermId::new(3);
    let res2 = nixie_core::ast::TermId::new(4);
    bv.build_with(&mut sat, |bv| {
        assert!(bv.define_const_big(val, &BigUint::from(0x80_u64), 8));
        assert!(bv.define_const_big(amt, &BigUint::from(4_u64), 8));
        assert!(bv.bv_lshr(res, val, amt));
        assert!(bv.define_const_big(amt2(), &BigUint::from(12_u64), 8));
        assert!(bv.bv_lshr(res2, val, amt2()));
    });
    for (i, bit) in bv.debug_bits(res).unwrap().iter().enumerate() {
        let want = (0x08u64 >> i) & 1 == 1;
        assert_eq!(bv.const_bit_value(*bit), Some(want), "lshr bit {i}");
    }
    for bit in bv.debug_bits(res2).unwrap() {
        assert_eq!(bv.const_bit_value(*bit), Some(false), "overshift bit");
    }
}

/// Test helper: the TermId used for the second (overshift) amount above.
fn amt2() -> nixie_core::ast::TermId {
    nixie_core::ast::TermId::new(5)
}

#[test]
fn boolean_circuit_negations_use_a_heap_worklist() {
    use nixie_core::ast::{TermKind, TermManager};
    let mut manager = TermManager::new();
    let base = manager.mk_var("deep", manager.sorts.bool_sort);
    let mut root = base;
    for _ in 0..20_000 {
        root = manager.intern_term(TermKind::Not(root), manager.sorts.bool_sort);
    }
    let mut solver = BvSolver::new();
    assert!(solver.encode_bool_node(root, &manager).is_some());
    solver.pin_bool_term(root, true);
    solver.pin_bool_term(base, false);
    assert!(matches!(
        solver.check().expect("check"),
        TheoryResult::Unsat(_)
    ));
}

#[test]
fn the_first_scoped_constant_does_not_define_a_variable_permanently() {
    let mut solver = BvSolver::new();
    let x = TermId::new(100);
    solver.push();
    assert!(solver.assert_const(x, 5, 8));
    assert!(matches!(solver.check().expect("check"), TheoryResult::Sat));
    solver.pop();
    assert!(solver.assert_const(x, 7, 8));
    assert!(matches!(solver.check().expect("check"), TheoryResult::Sat));
    assert_eq!(solver.get_value(x), Some(7));
}

#[test]
fn order_encoding_shortcuts_retract_with_their_assertions() {
    use nixie_core::ast::TermManager;
    let mut manager = TermManager::new();
    let sort = manager.sorts.bitvec(4);
    let args: Vec<_> = (0..3)
        .map(|i| manager.mk_var(&format!("a{i}"), sort))
        .collect();
    let eq = manager.mk_eq(args[0], args[1]);
    let mut solver = BvSolver::new();
    for &arg in &args {
        solver.new_bv(arg, 4);
    }
    solver.push();
    assert!(solver.assert_formula_true(eq, &manager));
    solver.pop();
    solver.push();
    assert!(solver.assert_distinct_order_network(&args, &manager));
    assert!(matches!(
        solver.check().expect("distinct"),
        TheoryResult::Sat
    ));
    solver.pop();
    assert!(solver.assert_eq(args[0], args[1]));
    assert!(matches!(solver.check().expect("equal"), TheoryResult::Sat));
}

#[test]
fn model_equalities_never_merge_different_bitvector_sorts() {
    let mut solver = BvSolver::new();
    let a = TermId::new(11);
    let b = TermId::new(12);
    assert!(solver.assert_const(a, 1, 8));
    assert!(solver.assert_const(b, 1, 16));
    assert!(matches!(solver.check().expect("check"), TheoryResult::Sat));
    solver.extract_model_equalities();
    assert!(solver.shared_equalities.is_empty());
    let model = solver.get_model();
    assert!(model.contains(&(a, a)) && model.contains(&(b, b)));
}

/// Gate structural hashing (default on; `NIXIE_BV_GATE_SH=0` opts out):
/// identical gates over the same operand variables – in either operand
/// order – must share one signal, and distinct inputs must never alias.
/// This is the mechanism behind the 2026-11-15 default flip (Sage2
/// timeouts crossing at 1.7–6×, `smulov2bw*` closures; see
/// `agent/memory/studies/2026-11-15-bv-andfold-soundness-and-termrules.md`).
#[test]
fn gate_structural_hashing_shares_identical_gates() {
    let mut s = BvSolver::new();
    s.gates.probe = true;
    let a = s.sat.new_var();
    let b = s.sat.new_var();
    let g1 = s.gate_and(Sig::Var(a), Sig::Var(b));
    let g2 = s.gate_and(Sig::Var(b), Sig::Var(a));
    assert_eq!(g1, g2, "commuted operands must hash to the same gate");
    let x1 = s.gate_xor(Sig::Var(a), Sig::Var(b));
    let x2 = s.gate_xor(Sig::Var(b), Sig::Var(a));
    assert_eq!(x1, x2);
    let o1 = s.gate_or(Sig::Var(a), Sig::Var(b));
    let o2 = s.gate_or(Sig::Var(b), Sig::Var(a));
    assert_eq!(o1, o2);
    // Distinct inputs never alias (also across operators: an and over
    // (a, b) is never handed out for the or/xor over the same pair).
    let c = s.sat.new_var();
    assert_ne!(g1, s.gate_and(Sig::Var(a), Sig::Var(c)));
    assert_ne!(g1, x1);
    assert_ne!(x1, o1);
    // Idempotent operands fold before the map is consulted.
    assert_eq!(s.gate_and(Sig::Var(a), Sig::Var(a)), Sig::Var(a));
}

/// The opt-out arm: with the map disabled, commuted gates allocate
/// distinct variables (the historical behavior the flag restores).
#[test]
fn gate_structural_hashing_opt_out_allocates() {
    let mut s = BvSolver::new();
    s.gates.probe = false;
    let a = s.sat.new_var();
    let b = s.sat.new_var();
    let g1 = s.gate_and(Sig::Var(a), Sig::Var(b));
    let g2 = s.gate_and(Sig::Var(b), Sig::Var(a));
    assert_ne!(g1, g2);
}

/// Issue #173: `reset` rebuilds the embedded SAT instance from variable 0,
/// so every table that names its variables has to go with it – and the IR
/// mode's deferred definitions (`var → node`) did not.  A definition left
/// pending (blasted, never checked) then attached to whichever bit was next
/// given that index.
///
/// Here the first generation leaves `nx_i ↦ ¬x_i` pending; after the reset
/// two *free* vectors take the same indices, and the stale entries read as
/// `z_i ⇔ ¬y_i`: `y = z = 1111` came back `Unsat`.  The eager QF_BV dispatch
/// hits the shape whenever its preprocessor rewrites the assertion the
/// assert-time blast saw (`(not (bvule c x))` under an `ite`), because the
/// second blast then allocates in a different order.
#[test]
fn reset_drops_the_ir_definitions_of_the_var_space_it_discards() {
    use nixie_core::ast::TermId;
    let knobs = crate::Knobs {
        bv_ir: true,
        ..crate::Knobs::default()
    };
    let mut bv = BvSolver::with_config(BvConfig {
        knobs,
        ..BvConfig::default()
    });

    let (x, nx) = (TermId::new(1), TermId::new(2));
    bv.new_bv(x, 4);
    assert!(bv.bv_not(nx, x));
    assert!(
        !bv.ir_defs.is_empty(),
        "the first generation must leave definitions pending, or this test pins nothing"
    );

    Theory::reset(&mut bv);
    assert!(
        bv.ir_defs.is_empty() && bv.ir_defs_journal.is_empty(),
        "a deferred definition outlived the variables it names"
    );

    let (y, z) = (TermId::new(3), TermId::new(4));
    bv.new_bv(y, 4);
    bv.new_bv(z, 4);
    let yb = bv.get_bv(y).expect("y is blasted").clone();
    let zb = bv.get_bv(z).expect("z is blasted").clone();
    for i in 0..4 {
        bv.pin_for_test(yb.bits[i], true);
        bv.pin_for_test(zb.bits[i], true);
    }
    assert_eq!(
        bv.check_embedded_for_test(),
        nixie_sat::SolverResult::Sat,
        "two free vectors are independent"
    );
}

/// The embedded engine's seed is the configuration's ([`BvConfig::sat_rng_seed`],
/// the `NIXIE_SAT_SEED` row the orchestrator hands down; issue #294): on a
/// search this engine has to work for – 16-bit `x² = 1`, `x ≠ 1`, `x ≠ −1`,
/// `x < 2¹⁵ − 1`, unsat since `x² ≡ 1 (mod 2¹⁶)` leaves `x ∈ {1, 32767,
/// 32769, 65535}` and every one is excluded – two seeds are two trajectories
/// and one seed is one, the verdict every seed's.  No other switch of the
/// orchestrator's table reaches this engine: its configuration is its own,
/// the seed aside.
#[test]
fn the_embedded_engine_searches_the_configured_seed() {
    // What the engine's switches are without a seed (its own configuration,
    // the sweep switched off above it): the seed apart, they are the same.
    let plain = BvSolver::new().sat.config().knobs;
    assert_eq!(plain.rng_seed, None);
    let run = |seed: Option<u64>| {
        let mut s = BvSolver::with_config(BvConfig {
            sat_rng_seed: seed,
            ..BvConfig::default()
        });
        let mut expected = plain;
        expected.rng_seed = seed;
        assert_eq!(s.sat.config().knobs, expected);
        let w = 16;
        let (x, sq, one, minus_one, bound) = (
            TermId::new(1),
            TermId::new(2),
            TermId::new(3),
            TermId::new(4),
            TermId::new(5),
        );
        s.new_bv(x, w);
        s.bv_mul(sq, x, x);
        s.assert_const(one, 1, w);
        s.assert_eq(sq, one);
        s.assert_neq(x, one);
        s.assert_const(minus_one, 65_535, w);
        s.assert_neq(x, minus_one);
        s.assert_const(bound, 32_767, w);
        s.assert_ult(x, bound);
        let result = s.check();
        let stats = s.sat.stats();
        assert!(
            matches!(result, Ok(TheoryResult::Unsat(_))),
            "every seed refutes it: {result:?}"
        );
        (stats.conflicts, stats.decisions)
    };
    let unseeded = run(None);
    let unseeded_again = run(None);
    let one = run(Some(1));
    let one_again = run(Some(1));
    let two = run(Some(2));
    assert_ne!(unseeded.1, 0, "the engine searches: {unseeded:?}");
    assert_eq!(unseeded, unseeded_again, "one seed, one trajectory");
    assert_eq!(one, one_again, "one seed, one trajectory");
    assert_ne!(one, two, "two seeds, two trajectories: {one:?} vs {two:?}");
    assert_ne!(unseeded, one, "the default seed is a seed of its own");
}
