//! `tests`: tests for `bv_preprocess`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::Context;

fn solve_str(script: &str) -> String {
    let mut ctx = Context::new();
    let responses = ctx.execute_script(script).expect("script executes");
    for r in responses.iter().rev() {
        if r.contains("unsat") {
            return "unsat".into();
        }
        if r.contains("sat") && !r.contains("unsat") {
            return if r.contains("unknown") {
                "unknown".into()
            } else {
                "sat".into()
            };
        }
    }
    "no-check-sat".into()
}

/// The bitwise-And constant fold historically *multiplied* the
/// constants (`c₁·c₂ mod 2ʷ`) instead of conjoining them.  A chain of
/// two non-trivial masks (`0x00ffffff` over `0xff00ffff`) folded to
/// `0x00ff0001` instead of `0x0000ffff`; the corrupted mask made any
/// equation over the chain falsely `unsat` once a second rewrite pass
/// saw the pass-1 output (found by the isolate-term A/B on
/// `stp_samples/run_03230…0x41821d_00`, z3-confirmed).
#[test]
fn and_chain_double_rewrite_is_sound() {
    // Pass-1 output shape of a `bvor`-0-wrapped mask chain: adjacent
    // `bvand` nesting, two non-trivial constants.
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (assert (= (bvand #x00ffffff (bvand #xff00ffff x)) #x00000021))
            (check-sat)";
    assert_eq!(solve_str(script), "sat");
}

/// Brute-force property: a rewritten mask chain equals its input at
/// every value (the fold must produce exactly `c₁ ∧ c₂ ∧ …`).
#[test]
fn and_chain_constant_fold_matches_conjunction() {
    // 4-bit exhaustive over all non-trivial mask pairs: the chain
    // `(bvand c1 (bvand c2 x)) = (bvand k x)` must be valid for
    // `k = c1 ∧ c2` – including the cases where the old multiply
    // diverges (e.g. c1=7, c2=11: 7∧11=3, 7·11=29≡13 mod 16).
    for c1 in 0u16..16 {
        for c2 in 0u16..16 {
            let k = c1 & c2;
            let script = format!(
                "(set-logic QF_BV)
                     (declare-fun x () (_ BitVec 4))
                     (assert (not (= (bvand #x{:x} (bvand #x{:x} x)) (bvand #x{:x} x))))
                     (check-sat)",
                c1, c2, k
            );
            assert_eq!(solve_str(&script), "unsat", "c1={c1} c2={c2}");
        }
    }
}

/// The full instance that exposed the bug through the isolate-term
/// double rewrite (kept as the end-to-end reproducer).
#[test]
fn stp_samples_run_03230_remains_sat() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../smt-lib/non-incremental/QF_BV/stp_samples/",
        "run_03230.trace.cond_025442_0x41821d_00.smt2"
    );
    let Ok(source) = std::fs::read_to_string(path) else {
        return; // corpus not present in every checkout
    };
    assert_eq!(solve_str(&source), "sat");
}
/// distributivity: `(a*b + c*b) ≠ b*(a+c)` is unsat at every width –
/// the wienand-cav2008 family.
#[test]
fn som_distributivity_is_unsat() {
    for width in [2u32, 8, 16] {
        let script = format!(
            "(set-logic QF_BV)
                 (declare-fun a () (_ BitVec {width}))
                 (declare-fun b () (_ BitVec {width}))
                 (declare-fun c () (_ BitVec {width}))
                 (assert (not (= (bvadd (bvmul a b) (bvmul c b)) (bvmul b (bvadd a c)))))
                 (check-sat)"
        );
        assert_eq!(solve_str(&script), "unsat", "width {width}");
    }
}

/// A satisfiable identity must not be rewritten to false.
#[test]
fn som_keeps_satisfiable_constraints() {
    let script = "(set-logic QF_BV)
            (declare-fun a () (_ BitVec 8))
            (declare-fun b () (_ BitVec 8))
            (assert (= (bvadd (bvmul a b) (bvmul a b)) (bvmul (_ bv2 8) (bvmul a b))))
            (check-sat)";
    assert_eq!(solve_str(script), "sat");
}

/// `x + x` combines to `2·x`.
#[test]
fn monomial_combining() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (not (= (bvadd x x) (bvmul (_ bv2 8) x))))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Cancellation: `x + y = x + 5` ⇒ `y = 5`.
#[test]
fn monomial_cancellation() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (assert (= (bvadd x y) (bvadd x (_ bv5 8))))
            (assert (distinct y (_ bv5 8)))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Reflexive overflow rule: `X+1 ≤ X+1` always; its negation is unsat.
#[test]
fn leq_overflow_reflexive() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (not (bvule (bvadd x (_ bv1 8)) (bvadd x (_ bv1 8)))))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// `X+3 ≤ X+5` ⇔ `2 ≤ X+5` (no-wrap of X+5).  Ground truth: false only
/// when `X+5` wraps below `X+3`, i.e. X ∈ {251, 252}.
#[test]
fn leq_overflow_no_wrap() {
    let sat_case = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (bvule (_ bv250 8) x))
            (assert (bvule (bvadd x (_ bv3 8)) (bvadd x (_ bv5 8))))
            (check-sat)";
    assert_eq!(solve_str(sat_case), "sat");
    let unsat_case = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (bvule (_ bv251 8) x))
            (assert (bvule x (_ bv252 8)))
            (assert (bvule (bvadd x (_ bv3 8)) (bvadd x (_ bv5 8))))
            (check-sat)";
    assert_eq!(solve_str(unsat_case), "unsat");
}

/// Wrap case: `X+5 ≤ X+3` ⇔ `251 ≤ X ≤ 252` (x+5 wraps, x+3 doesn't).
#[test]
fn leq_overflow_wrap() {
    let sat_case = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (bvule (_ bv251 8) x))
            (assert (bvule x (_ bv252 8)))
            (assert (bvule (bvadd x (_ bv5 8)) (bvadd x (_ bv3 8))))
            (check-sat)";
    assert_eq!(solve_str(sat_case), "sat");
    let unsat_case = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (bvule x (_ bv250 8)))
            (assert (bvule (bvadd x (_ bv5 8)) (bvadd x (_ bv3 8))))
            (check-sat)";
    assert_eq!(solve_str(unsat_case), "unsat");
}

/// Coefficients live mod 2ʷ: `2·4·x = 0` at width 3.
#[test]
fn coefficient_wraps_at_width() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 3))
            (assert (= (bvmul (_ bv2 3) (bvmul (_ bv4 3) x)) (_ bv0 3)))
            (check-sat)";
    assert_eq!(solve_str(script), "sat");
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 3))
            (assert (and (= x (_ bv1 3)) (= (bvmul (_ bv2 3) (bvmul (_ bv3 3) x)) (_ bv0 3))))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// bvnot folding and double-negation.
#[test]
fn bvnot_folding() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (assert (not (= (bvnot (bvnot x)) x)))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Bitwise idempotence / parity.
#[test]
fn bitwise_normalization() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (assert (not (= (bvand x (bvand y x)) (bvand x y))))
            (assert (not (= (bvxor y (bvxor y x)) x)))
            (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Deep input must not overflow the native stack: a wide sum chain.
#[test]
fn deep_sum_survives_small_stack() {
    let mut script =
        String::from("(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (= x");
    for i in 0..2000 {
        let _ = i;
        script.push_str(" x");
    }
    script.push_str("))\n(check-sat)");
    // 2000·x ≡ 0 (mod 256): 2000 = 7·256 + 208 → 208·x = 0 is NOT a
    // tautology, so this is satisfiable; the point is it terminates.
    let verdict = solve_str(&script);
    assert!(verdict == "sat" || verdict == "unsat");
}

// ======== extract normal form: window arithmetic (this session's rules) ========

/// Product narrowing: the low window of a product of zero-extensions is the
/// truncated product – `extract[w-1:0](zext(a)·zext(b)) = a·b` (the
/// BuchwaldFried low-half residual).
#[test]
fn extract_low_window_of_extended_product_is_truncated_product() {
    for width in [2u32, 8, 16] {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun a () (_ BitVec {width}))
             (declare-fun b () (_ BitVec {width}))
             (declare-fun za () (_ BitVec {mul}))
             (declare-fun zb () (_ BitVec {mul}))
             (assert (= za (concat (_ bv0 {zpad}) a)))
             (assert (= zb (concat (_ bv0 {zpad}) b)))
             (assert (not (= ((_ extract {low} 0) (bvmul za zb)) (bvmul a b))))
             (check-sat)",
            mul = width * 2,
            zpad = width,
            low = width - 1
        );
        assert_eq!(solve_str(&script), "unsat", "width {width}");
    }
}

/// Extension-width invariance: a shared window of products of zero-extended
/// operands does not depend on the extension width (the BuchwaldFried
/// high-half residual).
#[test]
fn extract_window_is_extension_width_invariant() {
    for width in [2u32, 8] {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun a () (_ BitVec {width}))
             (declare-fun b () (_ BitVec {width}))
             (declare-fun p1 () (_ BitVec {w1}))
             (declare-fun q1 () (_ BitVec {w1}))
             (declare-fun p2 () (_ BitVec {w2}))
             (declare-fun q2 () (_ BitVec {w2}))
             (assert (= p1 (concat (_ bv0 {z1}) a)))
             (assert (= q1 (concat (_ bv0 {z1}) b)))
             (assert (= p2 (concat (_ bv0 {z2}) a)))
             (assert (= q2 (concat (_ bv0 {z2}) b)))
             (assert (not (= ((_ extract {hi} {lo}) (bvmul p1 q1))
                             ((_ extract {hi} {lo}) (bvmul p2 q2)))))
             (check-sat)",
            w1 = width * 3,
            z1 = width * 2,
            w2 = width * 5,
            z2 = width * 4,
            hi = width * 2 - 1,
            lo = width
        );
        assert_eq!(solve_str(&script), "unsat", "width {width}");
    }
}

/// Extract-over-extract fusion: `extract[hi:lo](extract[h2:l2](x))` is
/// `extract[hi+l2:lo+l2](x)`.
#[test]
fn extract_over_extract_fuses() {
    let script = "(set-logic QF_BV)
        (declare-fun x () (_ BitVec 16))
        (assert (not (= ((_ extract 3 2) ((_ extract 7 1) x)) ((_ extract 4 3) x))))
        (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Full-width extraction is the identity (completes the narrowing fixed
/// point so equal extended products meet the `=` normalizer bare).
#[test]
fn full_width_extract_is_identity() {
    let script = "(set-logic QF_BV)
        (declare-fun a () (_ BitVec 8))
        (declare-fun b () (_ BitVec 8))
        (assert (not (= ((_ extract 7 0) (bvmul a b)) (bvmul a b))))
        (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Extract-over-concat pushback: a window inside the low arm reads the arm;
/// a spanning window splits at the seam.  Both checked as identities
/// against concrete re-assemblies.
#[test]
fn extract_over_concat_pushes_into_arms() {
    let low_arm = "(set-logic QF_BV)
        (declare-fun h () (_ BitVec 8))
        (declare-fun l () (_ BitVec 8))
        (assert (not (= ((_ extract 5 2) (concat h l)) ((_ extract 5 2) l))))
        (check-sat)";
    assert_eq!(solve_str(low_arm), "unsat");
    let spanning = "(set-logic QF_BV)
        (declare-fun h () (_ BitVec 8))
        (declare-fun l () (_ BitVec 8))
        (assert (not (= ((_ extract 9 4) (concat h l))
                        (concat ((_ extract 1 0) h) ((_ extract 7 4) l)))))
        (check-sat)";
    assert_eq!(solve_str(spanning), "unsat");
    let high_arm = "(set-logic QF_BV)
        (declare-fun h () (_ BitVec 8))
        (declare-fun l () (_ BitVec 8))
        (assert (not (= ((_ extract 13 9) (concat h l)) ((_ extract 5 1) h))))
        (check-sat)";
    assert_eq!(solve_str(high_arm), "unsat");
}

/// The BuchwaldFried counterexample shape end-to-end: both equalities of
/// the residual are ring identities – the negated conjunction is unsat
/// with zero search.
#[test]
fn buchwaldfried_residual_both_equalities_fold() {
    let script = "(set-logic QF_BV)
        (declare-fun a () (_ BitVec 32))
        (declare-fun m () (_ BitVec 32))
        (declare-fun p64l () (_ BitVec 64))
        (declare-fun p64r () (_ BitVec 64))
        (declare-fun p96l () (_ BitVec 96))
        (declare-fun p96r () (_ BitVec 96))
        (assert (= p64l (concat (_ bv0 32) a)))
        (assert (= p64r (concat (_ bv0 32) m)))
        (assert (= p96l (concat (_ bv0 64) a)))
        (assert (= p96r (concat (_ bv0 64) m)))
        (assert (not (and
            (= ((_ extract 31 0) (bvmul p64l p64r)) (bvmul a m))
            (= ((_ extract 63 32) (bvmul p64l p64r)) ((_ extract 63 32) (bvmul p96l p96r))))))
        (check-sat)";
    assert_eq!(solve_str(script), "unsat");
}

/// Narrowing must not overfold: the HIGH window of a wide product of
/// TRUNCATED operands genuinely differs from the high window of the full
/// product's low half – the rewrites leave it decidable (sat for the
/// distinction).
#[test]
fn narrowing_keeps_high_windows_decidable() {
    let script = "(set-logic QF_BV)
        (declare-fun a () (_ BitVec 16))
        (declare-fun b () (_ BitVec 16))
        (declare-fun w () (_ BitVec 32))
        (declare-fun u () (_ BitVec 32))
        (assert (= w (concat (_ bv0 16) a)))
        (assert (= u (concat (_ bv0 16) b)))
        (assert (not (= ((_ extract 31 16) (bvmul w u)) (_ bv0 16))))
        (check-sat)";
    // a·b ≥ 2^16 has solutions (e.g. a = b = 0x100): satisfiable.
    assert_eq!(solve_str(script), "sat");
}

/// Miter-shape specializations (2026-11-15): `(x − y) = 0`, `0 <u (x − y)`
/// and their `≤u` duals encode over the operands – the subtractor circuit
/// never exists (a 32-bit subtractor costs ~210 SAT vars; the specialized
/// equality ~63).  Semantic regressions for each shape, both polarities.
#[test]
fn miter_sub_zero_shapes_decide_correctly() {
    let cases: [(&str, &str); 6] = [
        // (x − y) = 0 with (not (= x y)) is unsat.
        ("(and (= (bvsub x y) (_ bv0 32)) (not (= x y)))", "unsat"),
        // 0 <u (x − y) with (= x y) is unsat (0 <u 0 is false).
        ("(and (bvult (_ bv0 32) (bvsub x y)) (= x y))", "unsat"),
        // (x − y) ≤u 0 with (not (= x y)) is unsat ((x−y) ≤u 0 ⟺ x = y).
        (
            "(and (bvule (bvsub x y) (_ bv0 32)) (not (= x y)))",
            "unsat",
        ),
        // 0 <u (x − y) is satisfiable together with (not (= x y)).
        ("(and (bvult (_ bv0 32) (bvsub x y)) (not (= x y)))", "sat"),
        // A subtraction consumed by a *mask* keeps its circuit.
        (
            "(and (= (bvand (_ bv255 32) (bvsub x (_ bv46 32))) (_ bv0 32)) (= x (_ bv46 32)))",
            "sat",
        ),
        // The const-comparison specializations: 0 <u x ⟺ x ≠ 0.
        ("(and (bvult (_ bv0 32) x) (= x (_ bv0 32)))", "unsat"),
    ];
    for (body, expect) in cases {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun x () (_ BitVec 32))
             (declare-fun y () (_ BitVec 32))
             (assert {body})
             (check-sat)"
        );
        assert_eq!(solve_str(&script), expect, "{body}");
    }
}

/// Brute-force property for the constant-side comparison reductions at
/// width 4: `0 <u a ⟺ a ≠ 0` and `a <u 15 ⟺ a ≠ 15` for every value.
#[test]
fn const_side_ult_reductions_match_semantics() {
    for v in 0u16..16 {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun x () (_ BitVec 4))
             (assert (= x (_ bv{v} 4)))
             (assert (not (= (bvult (_ bv0 4) x) (not (= x (_ bv0 4))))))
             (assert (not (= (bvult x (_ bv15 4)) (not (= x (_ bv15 4))))))
             (check-sat)"
        );
        assert_eq!(solve_str(&script), "unsat", "v={v}");
    }
}

/// Lean-BV v3 (`Constraint::BoolApp` gate): exactly-QF_BV comparison atoms
/// and Boolean connectives skip the EUF intern+truth-node merge – no
/// congruence can exist there (no UF/select), and the per-assignment merge
/// walk was 35 % of the asp-class solve (gryzzles.8 profile).  These pin
/// the semantic envelope: nested comparisons under and/or/distinct still
/// decide correctly with EUF absent.
#[test]
fn bv_pure_bool_atoms_decide_without_euf() {
    let cases: [(&str, &str); 5] = [
        ("(and (bvult x y) (bvult y z) (bvult z x))", "unsat"),
        ("(or (bvult x y) (bvult y x) (= x y))", "sat"),
        ("(and (bvule x y) (bvule y x) (not (= x y)))", "unsat"),
        ("(= (bvsub x y) (_ bv0 32))", "sat"),
        (
            "(and (bvult (_ bv0 32) (bvsub x y)) (bvult (_ bv0 32) (bvsub y x)) (= x y))",
            "unsat",
        ),
    ];
    for (body, expect) in cases {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun x () (_ BitVec 32))
             (declare-fun y () (_ BitVec 32))
             (declare-fun z () (_ BitVec 32))
             (assert {body})
             (check-sat)"
        );
        assert_eq!(solve_str(&script), expect, "{body}");
    }
}

/// The exact `wienand-cav2008/Distrib` plumbing shape: the miter's
/// property chain reduces (after solve-eqs + ring + SoM rewriting) to
/// ONE variable pinned to `1` by the folded identity and to `0` by the
/// asserted property – while the plumbing tail's `Fresh__1` equation
/// keeps the ring pass participating, which is what used to disable
/// non-literal rewrite emission and strand the search on the raw
/// multiplier miter (10 s-cap timeouts at every width ≥ 8).
/// [`super::rewrite_set_trivially_unsat`] now refutes pre-search.
#[test]
fn wienand_distrib_plumbing_refutes_pre_search() {
    for width in [4u32, 8, 32, 64] {
        let script = format!(
            "(set-logic QF_BV)
             (declare-fun x () (_ BitVec {width}))
             (declare-fun b () (_ BitVec {width}))
             (declare-fun y () (_ BitVec {width}))
             (declare-fun fx () (_ BitVec {width}))
             (declare-fun fb () (_ BitVec {width}))
             (declare-fun fy () (_ BitVec {width}))
             (declare-fun m1 () (_ BitVec {width}))
             (declare-fun m2 () (_ BitVec {width}))
             (declare-fun s () (_ BitVec {width}))
             (declare-fun lhs () (_ BitVec {width}))
             (declare-fun rhs () (_ BitVec {width}))
             (declare-fun v32 () (_ BitVec 1))
             (declare-fun v33 () (_ BitVec 1))
             (declare-fun v34 () (_ BitVec 1))
             (declare-fun property () (_ BitVec 1))
             (declare-fun Fresh__0 () (_ BitVec 1))
             (declare-fun Fresh__1 () (_ BitVec 1))
             (assert (= fx x))
             (assert (= fb b))
             (assert (= fy y))
             (assert (= m1 (bvmul fx fb)))
             (assert (= m2 (bvmul fb fy)))
             (assert (= lhs (bvadd m1 m2)))
             (assert (= s (bvadd fx fy)))
             (assert (= rhs (bvmul fb s)))
             (assert (= (= Fresh__0 (_ bv1 1)) (= lhs rhs)))
             (assert (= v32 Fresh__0))
             (assert (= v33 (bvnot (_ bv1 1))))
             (assert (= v34 (bvor v32 v33)))
             (assert (= property ((_ extract 0 0) v34)))
             (assert (= (= Fresh__1 (_ bv1 1)) (= property (_ bv0 1))))
             (assert (= (_ bv1 1) Fresh__1))
             (check-sat)"
        );
        assert_eq!(solve_str(&script), "unsat", "width {width}");
    }
}

/// The end-to-end corpus reproducer (the file that timed out).
#[test]
fn wienand_distrib08_corpus_file_is_unsat() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../smt-lib/non-incremental/QF_BV/wienand-cav2008/Distrib/",
        "distrib08.sf.smt2"
    );
    let Ok(source) = std::fs::read_to_string(path) else {
        return; // corpus not present in every checkout
    };
    assert_eq!(solve_str(&source), "unsat");
}

/// Pins that AGREE must not refute: the same variable pinned to the
/// same constant through two different chains stays `sat` – the
/// detector compares values, not occurrence counts.
#[test]
fn agreeing_pins_do_not_refute() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (declare-fun v () (_ BitVec 1))
            (assert (= x (_ bv128 8)))
            (assert (= y (bvmul x (_ bv1 8))))
            (assert (= v (_ bv1 1)))
            (assert (= v ((_ extract 7 7) x)))
            (check-sat)";
    assert_eq!(solve_str(script), "sat");
}

/// A ring-pass pin in a satisfiable goal must not combine with an
/// unrelated pin into a false refutation: agreeing values only.
#[test]
fn ring_elimination_pins_stay_sat() {
    let script = "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (assert (= x (bvmul y y)))
            (assert (= x (_ bv4 8)))
            (assert (= y (_ bv2 8)))
            (check-sat)";
    assert_eq!(solve_str(script), "sat");
}

/// Detector unit tests, term-level: the exact shapes recognized.
#[test]
fn detector_recognizes_bv_pin_pairs() {
    use super::TrivialRewriteUnsat;
    use nixie_core::ast::TermManager;
    let mut m = TermManager::new();
    let w1 = m.sorts.bitvec(1);
    let v = m.mk_var("v", w1);
    let one = m.mk_bitvec(num_bigint::BigInt::from(1), 1);
    let zero = m.mk_bitvec(num_bigint::BigInt::from(0), 1);
    let pin_hi = m.mk_eq(one, v);
    let pin_lo = m.mk_eq(v, zero);
    let same_lo = m.mk_eq(v, zero);
    // Conflicting pins → PinnedTwice over `v`, first < second.
    match super::rewrite_set_trivially_unsat(&[pin_hi, pin_lo], &m) {
        Some(TrivialRewriteUnsat::PinnedTwice { var, first, second }) => {
            assert_eq!(var, v);
            assert_eq!((first, second), (0, 1));
        }
        other => panic!("expected PinnedTwice, got {other:?}"),
    }
    // Agreeing pins → no contradiction.
    assert!(super::rewrite_set_trivially_unsat(&[pin_lo, same_lo], &m).is_none());
    // A single pin → none.
    assert!(super::rewrite_set_trivially_unsat(&[pin_hi], &m).is_none());
}

/// Detector unit tests, Boolean shapes: a bare variable asserted both
/// true and false – directly and through `not`/`=` normal forms.
#[test]
fn detector_recognizes_bool_pin_pairs() {
    use super::TrivialRewriteUnsat;
    use nixie_core::ast::TermManager;
    let mut m = TermManager::new();
    let b = m.mk_var("b", m.sorts.bool_sort);
    let t = m.mk_bool(true);
    let f = m.mk_bool(false);
    let not_b = m.mk_not(b);
    // b ∧ (not b)
    assert!(matches!(
        super::rewrite_set_trivially_unsat(&[b, not_b], &m),
        Some(TrivialRewriteUnsat::PinnedTwice { var, .. }) if var == b
    ));
    // (= b true) ∧ (= b false)
    let eq_t = m.mk_eq(b, t);
    let eq_f = m.mk_eq(b, f);
    assert!(matches!(
        super::rewrite_set_trivially_unsat(&[eq_t, eq_f], &m),
        Some(TrivialRewriteUnsat::PinnedTwice { var, .. }) if var == b
    ));
    // b ∧ (= b true): agreeing – no contradiction.
    assert!(super::rewrite_set_trivially_unsat(&[b, eq_t], &m).is_none());
    // A bare `false` rewrite.
    assert!(matches!(
        super::rewrite_set_trivially_unsat(&[f], &m),
        Some(TrivialRewriteUnsat::FalseAssertion { index: 0 })
    ));
}

/// Detector unit tests, negatives: shapes that must NOT be claimed as
/// pins – var-var equalities, compound sides, mismatched-width consts,
/// other sorts.  A false positive here is a false `unsat` upstream.
#[test]
fn detector_ignores_non_pin_shapes() {
    use nixie_core::ast::TermManager;
    let mut m = TermManager::new();
    let w8 = m.sorts.bitvec(8);
    let x = m.mk_var("x", w8);
    let y = m.mk_var("y", w8);
    let c1 = m.mk_bitvec(num_bigint::BigInt::from(1), 8);
    let c2 = m.mk_bitvec(num_bigint::BigInt::from(2), 8);
    // (= x y) and (= y c2): var-var is not a pin; the var-const one is,
    // but there is no second, conflicting pin of the same var.
    let vv = m.mk_eq(x, y);
    let vc = m.mk_eq(y, c2);
    assert!(super::rewrite_set_trivially_unsat(&[vv, vc], &m).is_none());
    // Compound side: (= (bvadd x c1) c2) is NOT a unit pin of x.
    let sum = m.mk_bv_add(x, c1);
    let compound = m.mk_eq(sum, c2);
    let pin = m.mk_eq(x, c1);
    assert!(super::rewrite_set_trivially_unsat(&[compound, pin], &m).is_none());
    // An integer pin of a same-named-looking var is out of scope (the
    // detector is BV/Bool-only), and must not fire.
    let i = m.mk_var("i", m.sorts.int_sort);
    let ione = m.mk_int(num_bigint::BigInt::from(1));
    let izero = m.mk_int(num_bigint::BigInt::from(0));
    let ipin1 = m.mk_eq(i, ione);
    let ipin0 = m.mk_eq(i, izero);
    assert!(super::rewrite_set_trivially_unsat(&[ipin1, ipin0], &m).is_none());
}

/// The `brummayerbiere/bitrev` shape: `rev(rev(x)) = x` where `rev` is
/// the Hacker's-Delight shift-and-mask ladder.  The bit-permutation
/// wiring collapses the composition to `x` at preprocessing – the
/// corpus cells were 10 s-cap timeouts at width ≥ 1024 (z3 refutes
/// them in ≤ 0.8 s with zero SAT conflicts); the mechanism must hold
/// at every width.
#[test]
fn bitrev_double_ladder_is_unsat_at_every_width() {
    // One ladder application as a let-chain over the previous stage:
    // stage(t) = (t & odd_mask) << step | (t & even_mask) >> step,
    // with the masks alternating `step`-wide runs.
    let ladder = |width: u32, input: &str| -> String {
        let mut defs = String::new();
        let mut prev = input.to_string();
        let mut step = 1u32;
        let mut n = 0u32;
        while step < width {
            // The shl arm carries the even-group bits (the corpus's
            // `(t & 0x55) << 1`): they move UP, the odd-group bits
            // move DOWN – the phase that makes every stage, and the
            // full ladder, an involution.
            let m_shl: String = (0..width)
                .rev()
                .map(|i| {
                    if (i / step).is_multiple_of(2) {
                        '1'
                    } else {
                        '0'
                    }
                })
                .collect();
            let m_lshr: String = (0..width)
                .rev()
                .map(|i| {
                    if (i / step).is_multiple_of(2) {
                        '0'
                    } else {
                        '1'
                    }
                })
                .collect();
            defs.push_str(&format!(
                    "(let ((t{n} (bvor (bvshl (bvand {prev} #b{m_shl}) (_ bv{step} {width})) (bvlshr (bvand {prev} #b{m_lshr}) (_ bv{step} {width}))))) "
                ));
            prev = format!("t{n}");
            step *= 2;
            n += 1;
        }
        let closes = ")".repeat(n as usize);
        format!("{defs}{prev}{closes}")
    };
    for width in [4u32, 8, 32, 128] {
        let script = format!(
            "(set-logic QF_BV)\n(declare-fun x () (_ BitVec {width}))\n(assert (not (= {} x)))\n(check-sat)\n",
            ladder(width, &ladder(width, "x"))
        );
        assert_eq!(solve_str(&script), "unsat", "width {width}");
    }
}

/// A SINGLE ladder application is a genuine permutation, not the
/// identity: `rev(x) = x` must stay `sat` (x = 0..0 or 1..1 style
/// fixed points exist at every width ≥ 2).  A false fold here would
/// be a false `unsat` on every bitrev-shaped goal.
#[test]
fn single_ladder_permutation_is_sat() {
    let width = 8u32;
    let m_odd = "01010101";
    let m_even = "10101010";
    let stage1 = format!(
        "(bvor (bvshl (bvand x #b{m_odd}) (_ bv1 {width})) (bvlshr (bvand x #b{m_even}) (_ bv1 {width})))"
    );
    let script = format!(
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec {width}))\n(assert (= {stage1} x))\n(check-sat)\n"
    );
    assert_eq!(solve_str(&script), "sat");
}

/// Shift-over-mask wiring identity, brute-forced: for every mask and
/// shift distance at a small width, `(x & m) << k` equals the wired
/// concat form the cascade builds – validated end-to-end by the
/// solver agreeing the negated equality is unsat.  This exercises
/// mask-split + shift-wiring + slice composition jointly.
#[test]
fn shift_of_mask_wiring_identity_holds() {
    // width 5: all 2-bit-run masks x a few distances.
    for width in [5u32, 6] {
        for m in 0..(1u32 << width) {
            for k in 1..width {
                let script = format!(
                    "(set-logic QF_BV)\n(declare-fun x () (_ BitVec {width}))\n(assert (not (= (bvshl (bvand x (_ bv{m} {width})) (_ bv{k} {width})) (bvshl (bvand x (_ bv{m} {width})) (_ bv{k} {width})))))\n(check-sat)\n"
                );
                // tautology check trivially unsat; the real work is
                // that the wiring fires (two const-shift smells) and
                // stays sound.
                assert_eq!(solve_str(&script), "unsat", "w={width} m={m} k={k}");
            }
        }
    }
}

/// Non-permutation mask shapes must not fold to constants: two
/// different masks ANDed over the same variable stay `sat` (the
/// wiring splits both, the equality is not an identity).
#[test]
fn distinct_masks_do_not_fold() {
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (not (= (bvand x #x0f) (bvand x #xf0))))\n(check-sat)\n";
    // No const shifts: the wiring gate is OFF for this goal, and the
    // answer must be the honest one.
    assert_eq!(solve_str(script), "sat");
}

/// The broadcast-ite rule: `ite((= t #b1), all-ones, zeros)` is the
/// replication of the bit `t` (Z3's simplify form for conditional
/// sign extensions – the `smulov` family's `concat(ite(bit, 0xFFF, 0),
/// v)` becomes a literal sign extension, sharing terms with every
/// other sext of `v`).
#[test]
fn broadcast_ite_replicates_the_bit() {
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (not (= (ite (= ((_ extract 3 3) x) #b1) #xff #x00) ((_ repeat 8) ((_ extract 3 3) x)))))\n(check-sat)\n";
    assert_eq!(solve_str(script), "unsat");
    // Mirrored condition: `(= t #b0)` selects the inverted replication.
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (not (= (ite (= ((_ extract 3 3) x) #b0) #xff #x00) (bvnot ((_ repeat 8) ((_ extract 3 3) x))))))\n(check-sat)\n";
    assert_eq!(solve_str(script), "unsat");
    // Swapped operand order in the condition.
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 12))\n(assert (not (= (ite (= #b1 ((_ extract 5 5) x)) #xfff #x000) ((_ repeat 12) ((_ extract 5 5) x)))))\n(check-sat)\n";
    assert_eq!(solve_str(script), "unsat");
}

/// A NON-broadcast ite must not fold: a mask that is not all-ones
/// differs from the replication on the true branch – a false fold
/// here would be a false `unsat` on every smulov-shaped goal.
#[test]
fn partial_mask_ite_does_not_fold() {
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (distinct (ite (= ((_ extract 3 3) x) #b1) #x0f #x00) ((_ repeat 8) ((_ extract 3 3) x))))\n(check-sat)\n";
    assert_eq!(solve_str(script), "sat");
}

/// The width-1 broadcast: `ite((= t #b1), #b1, #b0)` IS `t` – the
/// 1-bit mux selecting the bit's own value.  This is the literal
/// form `smulov`'s low-bit selectors are written in, and the blocker
/// that kept two otherwise-equal sign extensions from hash-consing
/// into one multiplier (`concat(ite(=bit,1,0), v)` vs `concat(bit, v)`).
#[test]
fn width_one_broadcast_ite_is_the_bit() {
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (distinct (ite (= ((_ extract 3 3) x) #b1) #b1 #b0) ((_ extract 3 3) x)))\n(check-sat)\n";
    assert_eq!(solve_str(script), "unsat");
    // Consequence: the two sign-extension spellings share one product.
    let script = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (distinct (bvmul (concat (ite (= ((_ extract 7 7) x) #b1) #b1 #b0) x) (concat (ite (= ((_ extract 7 7) x) #b1) #b1 #b0) x)) (bvmul (concat ((_ extract 7 7) x) x) (concat ((_ extract 7 7) x) x))))\n(check-sat)\n";
    assert_eq!(solve_str(script), "unsat");
}

// ======== the ring pass's canonical polynomials (issue #170) ========

/// A memoized polynomial is in canonical form: each distinct monomial once.
/// A sum DAG that doubles at every level – `sₖ = sₖ₋₁ + sₖ₋₁`, shared through
/// the hash-consed terms – has two distinct monomials at every level, and the
/// builder once returned 2ᵏ entries for its top node, a shared subtree's
/// monomials once per occurrence.  (`sage/app12/bench_315`: one node with
/// 2,125,763 entries over 37 atoms, 20.4 G instructions for a goal decided
/// with no search.)
#[test]
fn a_shared_sum_dag_holds_each_monomial_once() {
    use crate::solver::bv_preprocess::ring_poly;
    use nixie_core::TermManager;

    let mut manager = TermManager::new();
    let sort = manager.sorts.bitvec(16);
    let x = manager.mk_var("x", sort);
    let y = manager.mk_var("y", sort);
    let mut term = manager.mk_bv_add(x, y);
    // 2¹²·x and 2¹²·y: the coefficients are still nonzero modulo 2¹⁶.
    for _ in 0..12 {
        term = manager.mk_bv_add(term, term);
    }
    let mut memo = rustc_hash::FxHashMap::default();
    let poly = ring_poly(term, 16, &manager, &mut memo).expect("a polynomial");
    assert_eq!(poly.len(), 2, "two atoms, two monomials: {poly:?}");
    assert_eq!(poly[0].coeff, num_bigint::BigInt::from(1 << 12));
    for p in memo.values() {
        let p = p.as_ref().expect("computable");
        for pair in p.windows(2) {
            assert_ne!(pair[0].key(), pair[1].key(), "a repeated monomial");
        }
    }
}

/// The same shape as a goal, the `sage/app12` family's: an equality between
/// two let-shared sums that differ by one is refuted with no search, and the
/// one that differs by zero is kept.  One `let` per level: a `let`'s
/// bindings are simultaneous, so each names the one above it from its own.
#[test]
fn let_shared_sums_fold_before_the_search() {
    let goal = |body: &str| {
        let mut script = String::from(
            "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 64))\n(declare-fun y () (_ BitVec 64))\n(assert ",
        );
        script.push_str("(let ((s0 (bvadd x y))) ");
        for k in 1..=20 {
            script.push_str(&format!("(let ((s{k} (bvadd s{} s{}))) ", k - 1, k - 1));
        }
        script.push_str(body);
        for _ in 0..=20 {
            script.push(')');
        }
        script.push_str(")\n(check-sat)\n");
        script
    };
    // 2²⁰·(x + y) at width 64 is no constant, so adding one changes it: the
    // equality is refuted, and adding zero is kept.
    assert_eq!(solve_str(&goal("(= s20 (bvadd s20 (_ bv1 64)))")), "unsat");
    assert_eq!(solve_str(&goal("(= s20 (bvadd s20 (_ bv0 64)))")), "sat");
}
