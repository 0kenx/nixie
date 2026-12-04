//! Division and remainder bit-blasting for `bvudiv`, `bvurem`, `bvsdiv`,
//! and `bvsrem`.
//!
//! Split out of `solver.rs` to keep that file under the 2000-line policy.
//!
//! The Euclidean relation `a = q*b + r` with `0 <= r < |b|` is encoded once,
//! in [`BvSolver::encode_div_rem`], and the four operators call it; the
//! SMT-LIB divide-by-zero conventions and the sign fix-ups are each
//! operator's own. Two side constraints keep the relation *exact*
//! (soundness-critical):
//!
//! 1. The product `q*b` is computed at double width and its high half is
//!    forced to zero (when `b != 0`), so `q*b` cannot wrap modulo `2^w`.
//! 2. The final sum `q*b + r` is formed with a carry-exposing adder whose
//!    carry-out is forced to zero (when `b != 0`), so `q*b + r` cannot wrap
//!    either. Without this the equation degrades to `(q*b + r) mod 2^w = a`,
//!    admitting spurious quotients (e.g. width 4, `udiv(1, 3)` accepting
//!    `q = 5, r = 2` because `15 + 2` wraps to `1`).
//!
//! Four copies of the circuit once disagreed in exactly this way – a guard
//! present in one and missing in another is a wrong answer, not a style
//! difference (issue #131).

use super::BvSolver;
use nixie_core::ast::TermId;
use nixie_sat::{Lit, Var};
use smallvec::SmallVec;

/// `width` fresh solver variables.
fn fresh(sat: &mut nixie_sat::Solver, width: usize) -> SmallVec<[Var; 32]> {
    (0..width).map(|_| sat.new_var()).collect()
}

impl BvSolver {
    /// Unsigned division: result = a / b (unsigned)
    /// If b = 0, result is all 1s (SMT-LIB semantics)
    pub fn bv_udiv(&mut self, result: TermId, a: TermId, b: TermId) -> bool {
        let Some((va, vb)) = self.binop_bits(a, b) else {
            return false;
        };
        let width = va.width as usize;
        if width == 0 {
            return false;
        }
        let Some(r) = self.result_bits(result, va.width) else {
            return false;
        };

        let b_is_zero = self.encode_is_zero(&vb.bits);
        let (quot_bits, _rem_bits) = self.encode_div_rem(&va.bits, &vb.bits, b_is_zero);

        // All 1s for division by zero result
        let all_ones = fresh(&mut self.sat, width);
        for &one in &all_ones {
            self.define([Lit::pos(one)]);
        }

        // result = b_is_zero ? all_ones : quot_bits
        for i in 0..width {
            self.encode_mux(r.bits[i], b_is_zero, all_ones[i], quot_bits[i]);
        }
        true
    }

    /// Unsigned remainder: result = a % b (unsigned)
    /// If b = 0, result = a (SMT-LIB semantics)
    pub fn bv_urem(&mut self, result: TermId, a: TermId, b: TermId) -> bool {
        let Some((va, vb)) = self.binop_bits(a, b) else {
            return false;
        };
        let width = va.width as usize;
        if width == 0 {
            return false;
        }
        let Some(r) = self.result_bits(result, va.width) else {
            return false;
        };

        let b_is_zero = self.encode_is_zero(&vb.bits);
        let (_quot_bits, rem_bits) = self.encode_div_rem(&va.bits, &vb.bits, b_is_zero);

        // result = b_is_zero ? a : rem_bits
        for i in 0..width {
            self.encode_mux(r.bits[i], b_is_zero, va.bits[i], rem_bits[i]);
        }
        true
    }

    /// Signed division: result = a / b (signed, two's complement)
    /// If b = 0, result is all 1s (SMT-LIB semantics)
    pub fn bv_sdiv(&mut self, result: TermId, a: TermId, b: TermId) -> bool {
        let Some((va, vb)) = self.binop_bits(a, b) else {
            return false;
        };
        let width = va.width as usize;
        if width == 0 {
            return false;
        }
        let Some(r) = self.result_bits(result, va.width) else {
            return false;
        };

        // Check if divisor is zero
        let b_is_zero = self.encode_is_zero(&vb.bits);

        // Get sign bits
        let sign_a = va.bits[width - 1];
        let sign_b = vb.bits[width - 1];

        // Compute absolute values using MUX
        let abs_a = fresh(&mut self.sat, width);
        let abs_b = fresh(&mut self.sat, width);
        self.encode_abs(&abs_a, &va.bits);
        self.encode_abs(&abs_b, &vb.bits);

        // Create quot_abs and rem_abs for unsigned division
        let (quot_abs, _rem_abs) = self.encode_div_rem(&abs_a, &abs_b, b_is_zero);

        // Result sign: sign_a XOR sign_b
        let result_sign = self.sat.new_var();
        self.encode_xor(result_sign, sign_a, sign_b);

        // neg_quot = -quot_abs
        let neg_quot = fresh(&mut self.sat, width);
        self.encode_two_complement(&neg_quot, &quot_abs);

        // signed_quot = result_sign ? neg_quot : quot_abs
        let signed_quot = fresh(&mut self.sat, width);
        for i in 0..width {
            self.encode_mux(signed_quot[i], result_sign, neg_quot[i], quot_abs[i]);
        }

        // Divide-by-zero value, which – unlike `bvudiv` – is *not* simply
        // all-ones: unfolding the SMT-LIB definition of `bvsdiv` at `t = 0`
        // gives `bvudiv s 0 = -1` for a non-negative `s`, but
        // `bvneg (bvudiv (bvneg s) 0) = bvneg(-1) = 1` for a negative one.
        // (Reference: Z3's `bv_rewriter::mk_bv_sdiv_core`, whose `hi_div0`
        // branch builds `(ite (bvslt x 0) 1 #xff..f)`.)  Pinning the result
        // to all-ones for both signs made `(bvsdiv x #x0)` unable to take
        // the value `1`, refuting satisfiable formulas – the constant
        // folder in `bv_fold::bv_sdiv` already had the sign split, so the
        // two disagreed whenever the dividend stayed symbolic.
        //
        // Both candidate values share bit 0 = 1 and differ only above it,
        // where `-1` is all-ones and `1` is all-zeros; so bit 0 is a pinned
        // true and every higher bit is `not sign_a`.
        let one_bit = self.sat.new_var();
        self.define([Lit::pos(one_bit)]);
        let not_sign_a = self.sat.new_var();
        self.encode_not(not_sign_a, sign_a);

        // result = b_is_zero ? (sign_a ? 1 : -1) : signed_quot
        for i in 0..width {
            let div_zero_bit = if i == 0 { one_bit } else { not_sign_a };
            self.encode_mux(r.bits[i], b_is_zero, div_zero_bit, signed_quot[i]);
        }
        true
    }

    /// Signed remainder: result = a % b (signed)
    /// Sign of result matches sign of dividend a
    /// If b = 0, result = a (SMT-LIB semantics)
    pub fn bv_srem(&mut self, result: TermId, a: TermId, b: TermId) -> bool {
        let Some((va, vb)) = self.binop_bits(a, b) else {
            return false;
        };
        let width = va.width as usize;
        if width == 0 {
            return false;
        }
        let Some(r) = self.result_bits(result, va.width) else {
            return false;
        };

        // Check if divisor is zero
        let b_is_zero = self.encode_is_zero(&vb.bits);

        // Get sign bits
        let sign_a = va.bits[width - 1];

        // Compute absolute values using MUX
        let abs_a = fresh(&mut self.sat, width);
        let abs_b = fresh(&mut self.sat, width);
        self.encode_abs(&abs_a, &va.bits);
        self.encode_abs(&abs_b, &vb.bits);

        // Create quot_abs and rem_abs for unsigned division
        let (_quot_abs, rem_abs) = self.encode_div_rem(&abs_a, &abs_b, b_is_zero);

        // neg_rem = -rem_abs (for negative dividend case)
        let neg_rem = fresh(&mut self.sat, width);
        self.encode_two_complement(&neg_rem, &rem_abs);

        // signed_rem = sign_a ? neg_rem : rem_abs
        // (sign of result matches sign of dividend)
        let signed_rem = fresh(&mut self.sat, width);
        for i in 0..width {
            self.encode_mux(signed_rem[i], sign_a, neg_rem[i], rem_abs[i]);
        }

        // result = b_is_zero ? a : signed_rem
        for i in 0..width {
            self.encode_mux(r.bits[i], b_is_zero, va.bits[i], signed_rem[i]);
        }
        true
    }

    /// A fresh variable that is true exactly when every bit of `bits` is
    /// zero – the divisor test the four division operators share.
    fn encode_is_zero(&mut self, bits: &[Var]) -> Var {
        let is_zero = self.sat.new_var();
        self.encode_all_zero(is_zero, bits);
        is_zero
    }

    /// The absolute value of a two's-complement `bits`, written into the
    /// caller's fresh `abs`: `abs = sign ? -bits : bits`. Allocates the
    /// negation's variables itself, after the caller's.
    fn encode_abs(&mut self, abs: &[Var], bits: &[Var]) {
        let width = bits.len();
        let sign = bits[width - 1];
        // neg = -bits (two's complement)
        let neg = fresh(&mut self.sat, width);
        self.encode_two_complement(&neg, bits);
        // abs = sign ? neg : bits
        for i in 0..width {
            self.encode_mux(abs[i], sign, neg[i], bits[i]);
        }
    }

    /// The Euclidean division circuit: fresh quotient and remainder
    /// variables with `a = quot * b + rem` holding *exactly* (not modulo
    /// `2^w`) and `rem < b` whenever `b != 0`, where `b_is_zero` is the
    /// caller's divisor test on `b` (so that a signed operator, which takes
    /// the absolute values first, tests the original operand).
    ///
    /// Fresh variables, in order: `width` quotient bits, `width` remainder
    /// bits, `2 * width` product bits, `width` sum bits, the adder's carry
    /// variables, and the `rem < b` result. Both guards are guarded by
    /// `b_is_zero`, since at `b = 0` the quotient and remainder are free
    /// and the operator's divide-by-zero convention picks the result.
    fn encode_div_rem(
        &mut self,
        a_bits: &[Var],
        b_bits: &[Var],
        b_is_zero: Var,
    ) -> (SmallVec<[Var; 32]>, SmallVec<[Var; 32]>) {
        let width = a_bits.len();

        // Create quotient and remainder variables (free for the solver to
        // pick; the constraints below pin them when b != 0).
        let quot_bits = fresh(&mut self.sat, width);
        let rem_bits = fresh(&mut self.sat, width);

        // Encode: full_prod = quot * b using double-width to detect overflow
        // full_prod[0..width-1] = low bits, full_prod[width..2*width-1] = high bits
        let mut full_prod_bits: SmallVec<[Var; 64]> = SmallVec::new();
        for _ in 0..(2 * width) {
            full_prod_bits.push(self.sat.new_var());
        }
        self.encode_mul_full(&full_prod_bits, &quot_bits, b_bits);

        // The low bits are our prod
        let prod_bits: SmallVec<[Var; 32]> = full_prod_bits[0..width].iter().copied().collect();

        // Enforce: high bits of product are zero (no overflow) when b != 0
        for i in width..(2 * width) {
            // ~b_is_zero => ~full_prod_bits[i]
            // b_is_zero | ~full_prod_bits[i]
            self.define([Lit::pos(b_is_zero), Lit::neg(full_prod_bits[i])]);
        }

        // Encode: sum = prod + rem, capturing the carry-out.
        let sum_bits = fresh(&mut self.sat, width);
        let carry_out = self.encode_adder_carry(&sum_bits, &prod_bits, &rem_bits);

        // No wrap: q*b + r must fit in width when b != 0, else the
        // equation would only hold modulo 2^width and admit false quotients.
        self.add_guarded_not(b_is_zero, carry_out);

        // Enforce: a = sum (the division equation)
        for i in 0..width {
            self.encode_bit_eq(a_bits[i], sum_bits[i]);
        }

        // Enforce: rem < b (the remainder is less than the divisor) when
        // b != 0
        let rem_lt_b = self.sat.new_var();
        self.encode_ult_result(&rem_bits, b_bits, rem_lt_b);
        self.define([Lit::pos(b_is_zero), Lit::pos(rem_lt_b)]);

        (quot_bits, rem_bits)
    }
}
