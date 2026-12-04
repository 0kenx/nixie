//! The bit-blasted division circuit against the SMT-LIB semantics (#131).
//!
//! `bvudiv`, `bvurem`, `bvsdiv` and `bvsrem` are encoded once
//! (`BvSolver::encode_div_rem`) and called from four operators; this file
//! checks each operator's *accepted result set* against the reference
//! semantics: for small widths every `(a, b, q)` triple, so a spurious
//! quotient (the wrap-around defect the circuit's two guards exist for) or a
//! missing one is a failure, not just a different trajectory; for wide
//! widths, random pairs with the expected result and a few wrong ones.

use nixie_core::ast::TermId;
use nixie_theories::bv::BvSolver;
use nixie_theories::{Theory, TheoryCheckResult};

type Encode = fn(&mut BvSolver, TermId, TermId, TermId) -> bool;
type Ref = fn(u64, u64, u32) -> u64;

const OPS: [(&str, Encode, Ref); 4] = [
    ("bvudiv", BvSolver::bv_udiv, ref_udiv),
    ("bvurem", BvSolver::bv_urem, ref_urem),
    ("bvsdiv", BvSolver::bv_sdiv, ref_sdiv),
    ("bvsrem", BvSolver::bv_srem, ref_srem),
];

fn mask(w: u32) -> u64 {
    if w == 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// `v` read as a two's-complement `w`-bit integer.
fn signed(v: u64, w: u32) -> i64 {
    let shift = 64 - w;
    ((v << shift) as i64) >> shift
}

/// SMT-LIB `bvudiv`: all ones at a zero divisor.
fn ref_udiv(a: u64, b: u64, w: u32) -> u64 {
    a.checked_div(b).unwrap_or_else(|| mask(w))
}

/// SMT-LIB `bvurem`: the dividend at a zero divisor.
fn ref_urem(a: u64, b: u64, _w: u32) -> u64 {
    a.checked_rem(b).unwrap_or(a)
}

/// SMT-LIB `bvsdiv`: truncating toward zero; at a zero divisor, `-1` for a
/// non-negative dividend and `1` for a negative one; `MIN / -1` is `MIN`
/// (the result is taken modulo `2^w`).
fn ref_sdiv(a: u64, b: u64, w: u32) -> u64 {
    let (sa, sb) = (signed(a, w), signed(b, w));
    if b == 0 {
        if sa >= 0 { mask(w) } else { 1 }
    } else {
        ((sa.wrapping_div(sb)) as u64) & mask(w)
    }
}

/// SMT-LIB `bvsrem`: the sign of the dividend; the dividend at a zero
/// divisor; `MIN % -1` is `0`.
fn ref_srem(a: u64, b: u64, w: u32) -> u64 {
    let (sa, sb) = (signed(a, w), signed(b, w));
    if b == 0 {
        a
    } else {
        (sa.wrapping_rem(sb) as u64) & mask(w)
    }
}

/// Is `a op b == q` (all three pinned) satisfiable through the circuit?
fn circuit_accepts(encode: Encode, w: u32, a: u64, b: u64, q: u64) -> bool {
    let mut solver = BvSolver::new();
    let (x, y, r) = (TermId::new(1), TermId::new(2), TermId::new(3));
    solver.new_bv(x, w);
    solver.new_bv(y, w);
    solver.assert_const(x, a, w);
    solver.assert_const(y, b, w);
    assert!(
        encode(&mut solver, r, x, y),
        "the encoder refused the operands"
    );
    solver.assert_const(r, q, w);
    matches!(solver.check().expect("check"), TheoryCheckResult::Sat)
}

/// Widths 1 to 4, every `(a, b, q)`: the accepted set is exactly the
/// reference value.
#[test]
fn small_widths_accept_exactly_the_reference() {
    let mut checks = 0u64;
    for w in 1..=4u32 {
        let n = 1u64 << w;
        for (name, encode, reference) in OPS {
            for a in 0..n {
                for b in 0..n {
                    let expected = reference(a, b, w);
                    for q in 0..n {
                        let accepted = circuit_accepts(encode, w, a, b, q);
                        assert_eq!(
                            accepted,
                            q == expected,
                            "{name} width {w}: ({a:#x} op {b:#x}) == {q:#x} was {}, the reference is {expected:#x}",
                            if accepted { "accepted" } else { "rejected" }
                        );
                        checks += 1;
                    }
                }
            }
        }
    }
    assert_eq!(
        checks,
        4 * (8 + 64 + 512 + 4096),
        "every triple was checked"
    );
}

/// Widths 5 to 12 on 200 random pairs per operator, 16 to 32 on 60, 48 and
/// 64 on 20, and at
/// every one of those widths the edge operands (zero, one, `MIN`, `MAX`,
/// `-1`): the expected result accepted, a neighbour or a flipped bit
/// rejected.
#[test]
fn wide_widths_match_the_reference() {
    // A small deterministic generator (splitmix64), so no dependency.
    struct SplitMix64(u64);
    impl SplitMix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
    }
    let mut rng = SplitMix64(0x0D1B_5E4F_0A2C_7E11);
    let mut pairs_checked = 0u32;
    for w in [5u32, 6, 7, 8, 10, 12, 16, 24, 32, 48, 64] {
        let random_pairs = match w {
            0..=12 => 200,
            13..=32 => 60,
            _ => 20,
        };
        for (name, encode, reference) in OPS {
            let check_pair = |a: u64, b: u64, flip: u64| {
                let expected = reference(a, b, w);
                assert!(
                    circuit_accepts(encode, w, a, b, expected),
                    "{name} width {w}: ({a:#x} op {b:#x}) == {expected:#x} rejected"
                );
                for wrong in [expected ^ (1 << flip), expected.wrapping_add(1)] {
                    if wrong != expected {
                        assert!(
                            !circuit_accepts(encode, w, a, b, wrong & mask(w)),
                            "{name} width {w}: ({a:#x} op {b:#x}) == {wrong:#x} accepted, the reference is {expected:#x}"
                        );
                    }
                }
            };
            for _ in 0..random_pairs {
                let (a, b) = (rng.next() & mask(w), rng.next() & mask(w));
                let flip = rng.next() % w as u64;
                check_pair(a, b, flip);
                pairs_checked += 1;
            }
            for a in [0, 1, 1 << (w - 1), mask(w), mask(w) - 1] {
                for b in [0, 1, 1 << (w - 1), mask(w), (1 << (w - 1)) | 1] {
                    check_pair(a, b, rng.next() % w as u64);
                    pairs_checked += 1;
                }
            }
        }
    }
    assert_eq!(
        pairs_checked,
        4 * (6 * 200 + 3 * 60 + 2 * 20 + 11 * 25),
        "pairs were checked"
    );
}
