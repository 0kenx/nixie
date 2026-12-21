//! Model-guided linear arithmetic projection (LRA Loos–Weispfenning and LIA
//! Cooper / Omega dark shadow).
//!
//! Implements the unified tableau projection of Bjørner & Janota (2015) and
//! Z3's `math/simplex/model_based_opt.cpp` + `qe/mbp/mbp_arith.cpp`:
//! - **LRA**: model-guided Loos–Weispfenning test-point selection (`glb`/`lub`
//!   with strict-beats-non-strict tie-breaking, exact equality substitution,
//!   and `±∞` retirement when bounded on at most one side).
//! - **LIA**: model-guided Cooper + Omega dark shadow (`divides` elimination
//!   via `x = D·y + u`, equality elimination with divisibility `a | t`,
//!   Omega dark-shadow resolution when `(a - 1)(b - 1)` fits in the model gap,
//!   exact Cooper divisibility `|b| | (s + z)` otherwise, and constant-modulus
//!   `mod`/`div` elimination).
//!
//! Every arithmetic operation uses exact [`BigRational`] / [`BigInt`]. If a
//! literal is nonlinear or mentions an opaque term over a target variable,
//! that literal stays untouched in `residue` and the variable stays in
//! `remaining` (defense-in-depth soundness).

use super::Model;
use super::eval::{EvalVal, div_euclid, eval_term, gcd_bigint, lcm_bigint, mod_euclid, rat64};
use crate::ast::{TermId, TermKind, TermManager};
use crate::interner::Spur;
use crate::prelude::*;
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Guard against pathological row blow-up during a single projection call.
const MAX_ROWS: usize = 4096;
/// Guard against runaway LCM / coefficient bit-width explosion.
/// Kept at 30 bits so pairwise products of materialized coefficients/moduli
/// stay below `i64::MAX` in downstream `Rational64` simplex solvers.
const MAX_COEFF_BITS: u64 = 30;
/// Guard against deep recursive `divides`/`mod`/`div` chains.
const MAX_PROJECT_DEPTH: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RowKind {
    /// `Σ c_i v_i + c <= 0`
    Le,
    /// `Σ c_i v_i + c < 0`
    Lt,
    /// `Σ c_i v_i + c = 0`
    Eq,
    /// `modulus | (Σ c_i v_i + c)`
    Divides,
    /// `def_var = (Σ c_i v_i + c) mod modulus`
    Mod,
    /// `def_var = (Σ c_i v_i + c) div modulus`
    Div,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct VarCoeff {
    id: usize,
    coeff: BigRational,
}

#[derive(Debug, Clone)]
struct Row {
    alive: bool,
    /// Sorted by `id`, all coefficients non-zero.
    vars: Vec<VarCoeff>,
    coeff: BigRational,
    /// Exact model value of `Σ c_i v_i + c` when all participating variables
    /// have known values in the model.
    value: BigRational,
    kind: RowKind,
    modulus: BigInt,
    def_var: usize,
}

#[derive(Debug, Clone)]
struct Mbo {
    rows: Vec<Row>,
    var_values: Vec<BigRational>,
    var_is_int: Vec<bool>,
    var_has_model: Vec<bool>,
    var_to_rows: Vec<Vec<usize>>,
}

impl Mbo {
    fn new() -> Self {
        Self {
            rows: Vec::new(),
            var_values: Vec::new(),
            var_is_int: Vec::new(),
            var_has_model: Vec::new(),
            var_to_rows: Vec::new(),
        }
    }

    fn add_var(&mut self, value: BigRational, is_int: bool, has_model: bool) -> usize {
        let id = self.var_values.len();
        self.var_values.push(value);
        self.var_is_int.push(is_int);
        self.var_has_model.push(has_model);
        self.var_to_rows.push(Vec::new());
        id
    }

    fn eval_lin(&self, vars: &[VarCoeff], coeff: &BigRational) -> BigRational {
        let mut val = coeff.clone();
        for vc in vars {
            val += &vc.coeff * &self.var_values[vc.id];
        }
        val
    }

    fn row_has_model(&self, row: &Row) -> bool {
        let vars_ok = row.vars.iter().all(|vc| self.var_has_model[vc.id]);
        if !vars_ok {
            return false;
        }
        match row.kind {
            RowKind::Mod | RowKind::Div => self.var_has_model[row.def_var],
            _ => true,
        }
    }

    fn row_model_satisfied(&self, row: &Row) -> bool {
        if !self.row_has_model(row) {
            return false;
        }
        match row.kind {
            RowKind::Le => !row.value.is_positive(),
            RowKind::Lt => row.value.is_negative(),
            RowKind::Eq => row.value.is_zero(),
            RowKind::Divides => {
                row.value.is_integer()
                    && !row.modulus.is_zero()
                    && mod_euclid(row.value.numer(), &row.modulus).is_zero()
            }
            RowKind::Mod => {
                row.value.is_integer()
                    && !row.modulus.is_zero()
                    && self.var_values[row.def_var]
                        == BigRational::from_integer(mod_euclid(row.value.numer(), &row.modulus))
            }
            RowKind::Div => {
                row.value.is_integer()
                    && !row.modulus.is_zero()
                    && self.var_values[row.def_var]
                        == BigRational::from_integer(div_euclid(row.value.numer(), &row.modulus))
            }
        }
    }

    fn row_all_int(&self, row: &Row) -> bool {
        row.coeff.is_integer()
            && row
                .vars
                .iter()
                .all(|vc| self.var_is_int[vc.id] && vc.coeff.is_integer())
    }

    fn coeff_too_big(r: &BigRational) -> bool {
        r.numer().bits() > MAX_COEFF_BITS || r.denom().bits() > MAX_COEFF_BITS
    }

    fn row_too_big(row: &Row) -> bool {
        Self::coeff_too_big(&row.coeff)
            || row.modulus.bits() > MAX_COEFF_BITS
            || row.vars.iter().any(|vc| Self::coeff_too_big(&vc.coeff))
    }

    fn add_row(
        &mut self,
        mut vars: Vec<VarCoeff>,
        mut coeff: BigRational,
        mut kind: RowKind,
        modulus: BigInt,
        def_var: usize,
    ) -> Option<usize> {
        if self.rows.len() >= MAX_ROWS {
            return None;
        }
        // Sort and combine duplicate variable entries.
        vars.sort_by_key(|vc| vc.id);
        let mut merged: Vec<VarCoeff> = Vec::with_capacity(vars.len());
        for vc in vars {
            if vc.coeff.is_zero() {
                continue;
            }
            if let Some(last) = merged.last_mut()
                && last.id == vc.id
            {
                last.coeff += vc.coeff;
                if last.coeff.is_zero() {
                    merged.pop();
                }
            } else {
                merged.push(vc);
            }
        }

        // Strict inequality over pure integers tightens to `<=` with `+ 1`.
        let is_int_row = !merged.is_empty()
            && coeff.is_integer()
            && merged
                .iter()
                .all(|vc| self.var_is_int[vc.id] && vc.coeff.is_integer());
        if is_int_row && kind == RowKind::Lt {
            kind = RowKind::Le;
            coeff += BigRational::one();
        }

        let value = self.eval_lin(&merged, &coeff);
        let row = Row {
            alive: true,
            vars: merged,
            coeff,
            value,
            kind,
            modulus,
            def_var,
        };
        if Self::row_too_big(&row) {
            return None;
        }

        let row_id = self.rows.len();
        for vc in &row.vars {
            self.var_to_rows[vc.id].push(row_id);
        }
        self.rows.push(row);
        self.normalize_row(row_id);
        Some(row_id)
    }

    fn add_constraint(
        &mut self,
        vars: Vec<VarCoeff>,
        coeff: BigRational,
        kind: RowKind,
    ) -> Option<usize> {
        self.add_row(vars, coeff, kind, BigInt::zero(), 0)
    }

    fn add_divides(
        &mut self,
        vars: Vec<VarCoeff>,
        coeff: BigRational,
        modulus: BigInt,
    ) -> Option<()> {
        if modulus.is_zero() || modulus.is_one() {
            return Some(());
        }
        let m = modulus.abs();
        if m.bits() > MAX_COEFF_BITS {
            return None;
        }
        // Check if every coefficient and constant is already divisible by `m`.
        if coeff.is_integer() && vars.iter().all(|vc| vc.coeff.is_integer()) {
            let mut g = coeff.numer().abs();
            for vc in &vars {
                g = gcd_bigint(&g, vc.coeff.numer());
            }
            if mod_euclid(&g, &m).is_zero() {
                return Some(());
            }
        }
        self.add_row(vars, coeff, RowKind::Divides, m, 0)?;
        Some(())
    }

    fn add_lower_bound(&mut self, x: usize, lo: BigRational) -> Option<()> {
        self.add_constraint(
            vec![VarCoeff {
                id: x,
                coeff: -BigRational::one(),
            }],
            lo,
            RowKind::Le,
        )?;
        Some(())
    }

    fn add_upper_bound(&mut self, x: usize, hi: BigRational) -> Option<()> {
        self.add_constraint(
            vec![VarCoeff {
                id: x,
                coeff: BigRational::one(),
            }],
            -hi,
            RowKind::Le,
        )?;
        Some(())
    }

    fn add_mod(
        &mut self,
        vars: Vec<VarCoeff>,
        coeff: BigRational,
        modulus: BigInt,
        has_model: bool,
    ) -> Option<usize> {
        let m = modulus.abs();
        if m.is_zero() || m.bits() > MAX_COEFF_BITS {
            return None;
        }
        let inner_val = self.eval_lin(&vars, &coeff);
        let (v_val, v_has_model) = if has_model && inner_val.is_integer() {
            (
                BigRational::from_integer(mod_euclid(inner_val.numer(), &m)),
                true,
            )
        } else {
            (BigRational::zero(), false)
        };
        let v = self.add_var(v_val, true, v_has_model);
        self.add_row(vars, coeff, RowKind::Mod, m, v)?;
        Some(v)
    }

    fn add_div(
        &mut self,
        vars: Vec<VarCoeff>,
        coeff: BigRational,
        modulus: BigInt,
        has_model: bool,
    ) -> Option<usize> {
        let m = modulus.abs();
        if m.is_zero() || m.bits() > MAX_COEFF_BITS {
            return None;
        }
        let inner_val = self.eval_lin(&vars, &coeff);
        let (v_val, v_has_model) = if has_model && inner_val.is_integer() {
            (
                BigRational::from_integer(div_euclid(inner_val.numer(), &m)),
                true,
            )
        } else {
            (BigRational::zero(), false)
        };
        let v = self.add_var(v_val, true, v_has_model);
        self.add_row(vars, coeff, RowKind::Div, m, v)?;
        Some(v)
    }

    fn copy_row(&mut self, src: usize) -> Option<usize> {
        let r = self.rows[src].clone();
        self.add_row(r.vars, r.coeff, r.kind, r.modulus, r.def_var)
    }

    fn retire_row(&mut self, row_id: usize) {
        self.rows[row_id].alive = false;
    }

    fn get_coeff(&self, row_id: usize, x: usize) -> BigRational {
        let vars = &self.rows[row_id].vars;
        match vars.binary_search_by_key(&x, |vc| vc.id) {
            Ok(idx) => vars[idx].coeff.clone(),
            Err(_) => BigRational::zero(),
        }
    }

    fn scale_row(&mut self, row_id: usize, factor: &BigRational) -> bool {
        if factor.is_one() {
            return true;
        }
        let r = &mut self.rows[row_id];
        for vc in &mut r.vars {
            vc.coeff *= factor;
        }
        r.coeff *= factor;
        if r.kind == RowKind::Divides || r.kind == RowKind::Mod || r.kind == RowKind::Div {
            if !factor.is_integer() {
                return false;
            }
            r.modulus *= factor.numer().abs();
        }
        if r.kind != RowKind::Mod && r.kind != RowKind::Div {
            r.value *= factor;
        }
        !Self::row_too_big(r)
    }

    fn add_const(&mut self, row_id: usize, delta: &BigRational) -> bool {
        let r = &mut self.rows[row_id];
        r.coeff += delta;
        r.value += delta;
        !Self::row_too_big(r)
    }

    fn normalize_row(&mut self, row_id: usize) {
        let r = &self.rows[row_id];
        if !r.alive {
            return;
        }
        if matches!(r.kind, RowKind::Divides | RowKind::Mod | RowKind::Div) {
            return;
        }
        if r.vars.is_empty() {
            // Keep contradictory empty rows alive so the contradiction is
            // materialized as `false`; retire trivially true empty rows.
            let trivially_true = match r.kind {
                RowKind::Le => !r.coeff.is_positive(),
                RowKind::Lt => r.coeff.is_negative(),
                RowKind::Eq => r.coeff.is_zero(),
                _ => false,
            };
            if trivially_true {
                self.rows[row_id].alive = false;
            }
            return;
        }

        // If all coefficients and constant are integers, divide by their GCD.
        if !r.coeff.is_integer() || !r.vars.iter().all(|vc| vc.coeff.is_integer()) {
            return;
        }
        let mut g = r.vars[0].coeff.numer().abs();
        for vc in &r.vars[1..] {
            if g.is_one() {
                break;
            }
            g = gcd_bigint(&g, vc.coeff.numer());
        }
        if !r.coeff.is_zero() && !g.is_one() {
            g = gcd_bigint(&g, r.coeff.numer());
        }
        if g > BigInt::one() {
            let inv = BigRational::new(BigInt::one(), g);
            let _ = self.scale_row(row_id, &inv);
        }
    }

    /// Clear rational denominators from an integer-variable row so every
    /// coefficient is an integer. Returns `false` if bit limits are exceeded.
    fn clear_denominators(&mut self, row_id: usize) -> bool {
        let r = &self.rows[row_id];
        let mut l = r.coeff.denom().clone();
        for vc in &r.vars {
            l = lcm_bigint(&l, vc.coeff.denom());
            if l.bits() > MAX_COEFF_BITS {
                return false;
            }
        }
        if l.is_one() {
            return true;
        }
        self.scale_row(row_id, &BigRational::from_integer(l))
    }

    /// `row1 <- row1 + c * row2`.
    fn mul_add_linear(
        &mut self,
        same_sign: bool,
        row1: usize,
        c: &BigRational,
        row2: usize,
    ) -> bool {
        if c.is_zero() {
            return true;
        }
        let r2_vars = self.rows[row2].vars.clone();
        let r2_coeff = self.rows[row2].coeff.clone();
        let r2_value = self.rows[row2].value.clone();
        let r2_kind = self.rows[row2].kind;

        let r1_vars = core::mem::take(&mut self.rows[row1].vars);
        let mut new_vars = Vec::with_capacity(r1_vars.len() + r2_vars.len());
        let mut new_links: Vec<usize> = Vec::new();
        let (mut i, mut j) = (0, 0);

        while i < r1_vars.len() || j < r2_vars.len() {
            if j == r2_vars.len() {
                new_vars.extend_from_slice(&r1_vars[i..]);
                break;
            }
            if i == r1_vars.len() {
                for vc in &r2_vars[j..] {
                    let scaled = &vc.coeff * c;
                    if !scaled.is_zero() {
                        new_vars.push(VarCoeff {
                            id: vc.id,
                            coeff: scaled,
                        });
                        new_links.push(vc.id);
                    }
                }
                break;
            }
            let v1 = r1_vars[i].id;
            let v2 = r2_vars[j].id;
            if v1 == v2 {
                let sum = &r1_vars[i].coeff + (&r2_vars[j].coeff * c);
                if !sum.is_zero() {
                    new_vars.push(VarCoeff { id: v1, coeff: sum });
                }
                i += 1;
                j += 1;
            } else if v1 < v2 {
                new_vars.push(r1_vars[i].clone());
                i += 1;
            } else {
                let scaled = &r2_vars[j].coeff * c;
                if !scaled.is_zero() {
                    new_vars.push(VarCoeff {
                        id: v2,
                        coeff: scaled,
                    });
                    new_links.push(v2);
                }
                j += 1;
            }
        }

        let r1 = &mut self.rows[row1];
        r1.vars = new_vars;
        r1.coeff += &r2_coeff * c;
        r1.value += &r2_value * c;
        if !same_sign && r2_kind == RowKind::Lt {
            r1.kind = RowKind::Lt;
        } else if same_sign && r1.kind == RowKind::Lt && r2_kind == RowKind::Lt {
            r1.kind = RowKind::Le;
        }
        let ok = !Self::row_too_big(r1);
        for v in new_links {
            self.var_to_rows[v].push(row1);
        }
        ok
    }

    /// Integer resolution of opposite-sign `Le` rows `row_src` and `row_dst`
    /// on integer variable `x` (Omega dark shadow + Cooper divisibility).
    fn mul_add_int(
        &mut self,
        x: usize,
        src_c: &BigRational,
        row_src: usize,
        dst_c: &BigRational,
        row_dst: usize,
        use_model: bool,
    ) -> bool {
        if !src_c.is_integer() || !dst_c.is_integer() {
            return false;
        }
        let abs_src = src_c.abs();
        let abs_dst = dst_c.abs();

        // When either coefficient is ±1, `slack = 0` and exact resolution holds
        // without consulting the model at all.
        if abs_src.is_one() || abs_dst.is_one() {
            return self.scale_row(row_dst, &abs_src)
                && self.mul_add_linear(false, row_dst, &abs_dst, row_src);
        }

        if !use_model || !self.var_values[x].is_integer() {
            return false;
        }

        let x_val = self.var_values[x].clone();
        let slack = (&abs_src - BigRational::one()) * (&abs_dst - BigRational::one());
        let dst_val = &self.rows[row_dst].value - &x_val * dst_c;
        let src_val = &self.rows[row_src].value - &x_val * src_c;
        let distance = &abs_src * &dst_val + &abs_dst * &src_val + &slack;

        // Case 1: Omega dark shadow – the gap is wide enough to guarantee an
        // integer witness without emitting any divisibility predicate.
        if !distance.is_positive() {
            return self.scale_row(row_dst, &abs_src)
                && self.add_const(row_dst, &slack)
                && self.mul_add_linear(false, row_dst, &abs_dst, row_src);
        }

        // Case 2: Cooper finite disjunction – read the exact remainder `z` off
        // the model and emit `|b| | (t + z)`.
        if !dst_val.is_integer() || !src_val.is_integer() {
            return false;
        }

        if abs_dst <= abs_src {
            let m = abs_dst.numer().clone();
            let rem = mod_euclid(dst_val.numer(), &m);
            let z = if rem.is_zero() {
                BigInt::zero()
            } else {
                &m - rem
            };
            let z_rat = BigRational::from_integer(z);
            let coeffs_without_x: Vec<VarCoeff> = self.rows[row_dst]
                .vars
                .iter()
                .filter(|vc| vc.id != x)
                .cloned()
                .collect();
            let div_c = &self.rows[row_dst].coeff + &z_rat;
            if self.add_divides(coeffs_without_x, div_c, m).is_none() {
                return false;
            }
            self.add_const(row_dst, &z_rat)
                && self.scale_row(row_dst, &abs_src)
                && self.mul_add_linear(false, row_dst, &abs_dst, row_src)
        } else {
            let m = abs_src.numer().clone();
            let rem = mod_euclid(src_val.numer(), &m);
            let z = if rem.is_zero() {
                BigInt::zero()
            } else {
                &m - rem
            };
            let z_rat = BigRational::from_integer(z);
            let coeffs_without_x: Vec<VarCoeff> = self.rows[row_src]
                .vars
                .iter()
                .filter(|vc| vc.id != x)
                .cloned()
                .collect();
            let div_c = &self.rows[row_src].coeff + &z_rat;
            if self.add_divides(coeffs_without_x, div_c, m).is_none() {
                return false;
            }
            let z_shift = &z_rat * &abs_dst;
            self.scale_row(row_dst, &abs_src)
                && self.add_const(row_dst, &z_shift)
                && self.mul_add_linear(false, row_dst, &abs_dst, row_src)
        }
    }

    fn resolve(
        &mut self,
        row_src: usize,
        a1: &BigRational,
        row_dst: usize,
        x: usize,
        use_model: bool,
    ) -> bool {
        if !self.rows[row_dst].alive {
            return true;
        }
        let a2 = self.get_coeff(row_dst, x);
        if a2.is_zero() {
            return true;
        }
        let ok = if self.var_is_int[x] {
            if a1.is_positive() != a2.is_positive() {
                self.mul_add_int(x, a1, row_src, &a2, row_dst, use_model)
            } else {
                let abs_a1 = a1.abs();
                let neg_abs_a2 = -a2.abs();
                self.scale_row(row_dst, &abs_a1)
                    && self.mul_add_linear(false, row_dst, &neg_abs_a2, row_src)
            }
        } else {
            let same_sign = a1.is_positive() == a2.is_positive();
            let factor = -(&a2 / a1);
            self.mul_add_linear(same_sign, row_dst, &factor, row_src)
        };
        if ok {
            self.normalize_row(row_dst);
        }
        ok
    }

    /// Replace `x` by constant `c` in `row_id`.
    fn replace_var_const(&mut self, row_id: usize, x: usize, c: &BigRational) -> bool {
        let r = &mut self.rows[row_id];
        if !r.alive {
            return true;
        }
        let Ok(idx) = r.vars.binary_search_by_key(&x, |vc| vc.id) else {
            return true;
        };
        let coeff = r.vars.remove(idx).coeff;
        r.coeff += &coeff * c;
        r.value += &coeff * (c - &self.var_values[x]);
        !Self::row_too_big(r)
    }

    /// Replace `x` by `a * y + b` in `row_id`.
    fn replace_var_affine(
        &mut self,
        row_id: usize,
        x: usize,
        a: &BigRational,
        y: usize,
        b: &BigRational,
    ) -> bool {
        if !self.rows[row_id].alive {
            return true;
        }
        let coeff = self.get_coeff(row_id, x);
        if coeff.is_zero() {
            return true;
        }
        if !self.replace_var_const(row_id, x, b) {
            return false;
        }
        let new_c = &coeff * a;
        if !new_c.is_zero() {
            let y_val = self.var_values[y].clone();
            let r = &mut self.rows[row_id];
            match r.vars.binary_search_by_key(&y, |vc| vc.id) {
                Ok(idx) => {
                    r.vars[idx].coeff += &new_c;
                    if r.vars[idx].coeff.is_zero() {
                        r.vars.remove(idx);
                    }
                }
                Err(idx) => {
                    r.vars.insert(
                        idx,
                        VarCoeff {
                            id: y,
                            coeff: new_c.clone(),
                        },
                    );
                }
            }
            r.value += &new_c * &y_val;
            if Self::row_too_big(r) {
                return false;
            }
            self.var_to_rows[y].push(row_id);
        }
        true
    }

    /// Replace `x` by `a * y + b * z` in `row_id`.
    fn replace_var_linear2(
        &mut self,
        row_id: usize,
        x: usize,
        a: &BigRational,
        y: usize,
        b: &BigRational,
        z: usize,
    ) -> bool {
        if !self.rows[row_id].alive {
            return true;
        }
        let coeff = self.get_coeff(row_id, x);
        if coeff.is_zero() {
            return true;
        }
        let zero = BigRational::zero();
        if !self.replace_var_const(row_id, x, &zero) {
            return false;
        }
        for (target, scale) in [(y, a), (z, b)] {
            let new_c = &coeff * scale;
            if new_c.is_zero() {
                continue;
            }
            let t_val = self.var_values[target].clone();
            let r = &mut self.rows[row_id];
            match r.vars.binary_search_by_key(&target, |vc| vc.id) {
                Ok(idx) => {
                    r.vars[idx].coeff += &new_c;
                    if r.vars[idx].coeff.is_zero() {
                        r.vars.remove(idx);
                    }
                }
                Err(idx) => {
                    r.vars.insert(
                        idx,
                        VarCoeff {
                            id: target,
                            coeff: new_c.clone(),
                        },
                    );
                }
            }
            r.value += &new_c * &t_val;
            if Self::row_too_big(r) {
                return false;
            }
            self.var_to_rows[target].push(row_id);
        }
        true
    }

    /// Project a single variable `x` out of all live rows.
    ///
    /// Returns `true` if `x` was cleanly eliminated, `false` if projection
    /// bailed (in which case caller restores the snapshot and keeps `x`).
    fn project_var(&mut self, x: usize, depth: usize) -> bool {
        crate::stack_guard!(false);
        if depth > MAX_PROJECT_DEPTH {
            return false;
        }

        let row_ids = self.var_to_rows[x].clone();
        let mut seen = FxHashSet::default();
        let mut live_ids: Vec<usize> = Vec::new();
        for rid in row_ids {
            if !seen.insert(rid) {
                continue;
            }
            if !self.rows[rid].alive {
                continue;
            }
            if self.get_coeff(rid, x).is_zero() {
                continue;
            }
            live_ids.push(rid);
        }

        if live_ids.is_empty() {
            return true;
        }

        // Ensure integer variable rows have integer coefficients (clear
        // denominators when safe).
        let x_int = self.var_is_int[x];
        if x_int {
            for &rid in &live_ids {
                if !self.row_all_int(&self.rows[rid]) && !self.clear_denominators(rid) {
                    return false;
                }
            }
        }
        let all_rows_pure_int = !x_int
            || live_ids
                .iter()
                .all(|&rid| self.row_all_int(&self.rows[rid]));

        let use_model = self.var_has_model[x]
            && live_ids
                .iter()
                .all(|&rid| self.row_model_satisfied(&self.rows[rid]));

        let mut eq_rows: Vec<usize> = Vec::new();
        let mut lub_rows: Vec<usize> = Vec::new();
        let mut glb_rows: Vec<usize> = Vec::new();
        let mut divide_rows: Vec<usize> = Vec::new();
        let mut mod_rows: Vec<usize> = Vec::new();
        let mut div_rows: Vec<usize> = Vec::new();

        for &rid in &live_ids {
            let r = &self.rows[rid];
            let a = self.get_coeff(rid, x);
            match r.kind {
                RowKind::Eq => eq_rows.push(rid),
                RowKind::Divides => divide_rows.push(rid),
                RowKind::Mod => mod_rows.push(rid),
                RowKind::Div => div_rows.push(rid),
                RowKind::Le | RowKind::Lt => {
                    if a.is_positive() {
                        lub_rows.push(rid);
                    } else {
                        glb_rows.push(rid);
                    }
                }
            }
        }

        // 1. Divisibility rows mentioning `x`.
        if !divide_rows.is_empty() {
            if !x_int || !use_model || !all_rows_pure_int {
                return false;
            }
            return self.solve_divides(x, &divide_rows, &live_ids, depth);
        }

        // 2. Constant-modulus `mod`/`div` rows mentioning `x`.
        if !mod_rows.is_empty() || !div_rows.is_empty() {
            if !x_int || !use_model || !all_rows_pure_int {
                return false;
            }
            return self.solve_mod_div(x, &mod_rows, &div_rows, &live_ids, depth);
        }

        // 3. Equality row mentioning `x`: prefer smallest `|a|` (unit coeff first).
        if !eq_rows.is_empty() {
            let best_eq = *eq_rows
                .iter()
                .min_by(|&&r1, &&r2| {
                    self.get_coeff(r1, x)
                        .abs()
                        .cmp(&self.get_coeff(r2, x).abs())
                })
                .unwrap_or(&eq_rows[0]);
            return self.solve_for(best_eq, x, &live_ids, all_rows_pure_int);
        }

        // 4. Only inequalities (`Le`/`Lt`).
        // Unbounded on at least one side: retire all rows mentioning `x`.
        if lub_rows.is_empty() || glb_rows.is_empty() {
            for &rid in &live_ids {
                self.retire_row(rid);
            }
            return true;
        }

        // Guard against mixed Int/Real inequalities when `x` is Int: only allow
        // unit coefficients on at least one side.
        let lub_all_unit = lub_rows.iter().all(|&rid| self.get_coeff(rid, x).is_one());
        let glb_all_unit = glb_rows
            .iter()
            .all(|&rid| self.get_coeff(rid, x) == -BigRational::one());
        if x_int && !all_rows_pure_int && !(lub_all_unit || glb_all_unit) {
            return false;
        }

        // Small exact case (Z3 `model_based_opt.cpp` §1168): when both sides
        // are tiny and resolution needs no divisibilities, compute all pairs
        // directly (exact, model-independent, avoids redundant bound-ordering
        // literals).
        let exact_small = (lub_rows.len() <= 2 || glb_rows.len() <= 2)
            && lub_rows.len() <= 3
            && glb_rows.len() <= 3
            && (!x_int || lub_all_unit || glb_all_unit);
        if exact_small {
            for (i, &lub_id) in lub_rows.iter().enumerate() {
                let last = i + 1 == lub_rows.len();
                let coeff = self.get_coeff(lub_id, x);
                for &glb_id in &glb_rows {
                    let target = if last {
                        glb_id
                    } else {
                        let Some(copied) = self.copy_row(glb_id) else {
                            return false;
                        };
                        copied
                    };
                    if !self.resolve(lub_id, &coeff, target, x, use_model) {
                        return false;
                    }
                }
            }
            for &lub_id in &lub_rows {
                self.retire_row(lub_id);
            }
            return true;
        }

        // Model-guided selection (Loos–Weispfenning for LRA, Cooper/Omega for LIA).
        if !use_model || (x_int && !all_rows_pure_int) {
            return false;
        }

        let x_val = self.var_values[x].clone();

        // Find tightest upper bound (smallest `-t/a = x_val - row.value/a`,
        // strict `<` beats `<=` on ties, unit coeff beats non-unit on ties).
        let mut lub_best: Option<(usize, BigRational, bool, bool)> = None;
        for &rid in &lub_rows {
            let a = self.get_coeff(rid, x);
            let val = &x_val - (&self.rows[rid].value / &a);
            let strict = self.rows[rid].kind == RowKind::Lt;
            let unit = a.is_one();
            let better = match &lub_best {
                None => true,
                Some((_, best_val, best_strict, best_unit)) => {
                    val < *best_val
                        || (val == *best_val && strict && !*best_strict)
                        || (val == *best_val && strict == *best_strict && unit && !*best_unit)
                }
            };
            if better {
                lub_best = Some((rid, val, strict, unit));
            }
        }

        // Find tightest lower bound (largest `t/(-a) = x_val - row.value/a`,
        // strict `<` beats `<=` on ties, unit coeff beats non-unit on ties).
        let mut glb_best: Option<(usize, BigRational, bool, bool)> = None;
        for &rid in &glb_rows {
            let a = self.get_coeff(rid, x);
            let val = &x_val - (&self.rows[rid].value / &a);
            let strict = self.rows[rid].kind == RowKind::Lt;
            let unit = a == -BigRational::one();
            let better = match &glb_best {
                None => true,
                Some((_, best_val, best_strict, best_unit)) => {
                    val > *best_val
                        || (val == *best_val && strict && !*best_strict)
                        || (val == *best_val && strict == *best_strict && unit && !*best_unit)
                }
            };
            if better {
                glb_best = Some((rid, val, strict, unit));
            }
        }

        let Some((lub_idx, _, _, _)) = lub_best else {
            return false;
        };
        let Some((glb_idx, _, _, _)) = glb_best else {
            return false;
        };
        let row_index = if lub_rows.len() <= glb_rows.len() {
            lub_idx
        } else {
            glb_idx
        };

        let coeff = self.get_coeff(row_index, x);
        for &rid in &lub_rows {
            if rid != row_index && !self.resolve(row_index, &coeff, rid, x, true) {
                return false;
            }
        }
        for &rid in &glb_rows {
            if rid != row_index && !self.resolve(row_index, &coeff, rid, x, true) {
                return false;
            }
        }
        self.retire_row(row_index);
        true
    }

    /// Solve an equality row `a*x + t = 0` for `x`.
    fn solve_for(
        &mut self,
        eq_row: usize,
        x: usize,
        live_ids: &[usize],
        all_rows_pure_int: bool,
    ) -> bool {
        let mut a = self.get_coeff(eq_row, x);
        if a.is_zero() {
            return false;
        }
        if a.is_negative() {
            let neg1 = -BigRational::one();
            if !self.scale_row(eq_row, &neg1) {
                return false;
            }
            a = -a;
        }

        if self.var_is_int[x] {
            if !self.clear_denominators(eq_row) {
                return false;
            }
            self.normalize_row(eq_row);
            a = self.get_coeff(eq_row, x);
            if !a.is_integer() || !a.is_positive() {
                return false;
            }
            if !a.is_one() {
                if !all_rows_pure_int {
                    return false;
                }
                let coeffs_without_x: Vec<VarCoeff> = self.rows[eq_row]
                    .vars
                    .iter()
                    .filter(|vc| vc.id != x)
                    .cloned()
                    .collect();
                let c = self.rows[eq_row].coeff.clone();
                if self
                    .add_divides(coeffs_without_x, c, a.numer().clone())
                    .is_none()
                {
                    return false;
                }
            }
        }

        for &rid in live_ids {
            if rid == eq_row || !self.rows[rid].alive {
                continue;
            }
            let b = self.get_coeff(rid, x);
            if b.is_zero() {
                continue;
            }
            if !self.scale_row(rid, &a) {
                return false;
            }
            let neg_b = -b;
            if !self.mul_add_linear(false, rid, &neg_b, eq_row) {
                return false;
            }
            self.normalize_row(rid);
        }

        self.retire_row(eq_row);
        true
    }

    /// Eliminate `x` from `Divides` rows via `x = D*y + u`, then project `y`.
    fn solve_divides(
        &mut self,
        x: usize,
        divide_rows: &[usize],
        live_ids: &[usize],
        depth: usize,
    ) -> bool {
        crate::stack_guard!(false);
        let mut d = BigInt::one();
        for &rid in divide_rows {
            let m = self.rows[rid].modulus.abs();
            if m.is_zero() {
                return false;
            }
            d = lcm_bigint(&d, &m);
            if d.bits() > MAX_COEFF_BITS {
                return false;
            }
        }

        let x_val = self.var_values[x].clone();
        if !x_val.is_integer() {
            return false;
        }
        let u_int = mod_euclid(x_val.numer(), &d);
        let y_int = (x_val.numer() - &u_int) / &d;
        let u_rat = BigRational::from_integer(u_int);
        let d_rat = BigRational::from_integer(d);

        // In every divide row `m | (a*x + t)`, `m | D`, so substituting `x -> u`
        // eliminates `x` completely.
        let divide_set: FxHashSet<usize> = divide_rows.iter().copied().collect();
        for &rid in divide_rows {
            if !self.replace_var_const(rid, x, &u_rat) {
                return false;
            }
            // If all coefficients and constant are now divisible by modulus, retire.
            let m = self.rows[rid].modulus.clone();
            let r = &self.rows[rid];
            if r.coeff.is_integer() && r.vars.iter().all(|vc| vc.coeff.is_integer()) {
                let mut g = r.coeff.numer().abs();
                for vc in &r.vars {
                    g = gcd_bigint(&g, vc.coeff.numer());
                }
                if mod_euclid(&g, &m).is_zero() {
                    self.retire_row(rid);
                }
            }
        }

        let y = self.add_var(BigRational::from_integer(y_int), true, true);
        for &rid in live_ids {
            if divide_set.contains(&rid) || !self.rows[rid].alive {
                continue;
            }
            if !self.replace_var_affine(rid, x, &d_rat, y, &u_rat) {
                return false;
            }
            self.normalize_row(rid);
        }

        self.project_var(y, depth + 1)
    }

    /// Eliminate `x` from constant-modulus `Mod`/`Div` rows via `x = K*y + z`
    /// with `0 <= z < K` (Z3 `model_based_opt::solve_mod_div`).
    fn solve_mod_div(
        &mut self,
        x: usize,
        mod_rows: &[usize],
        div_rows: &[usize],
        live_ids: &[usize],
        depth: usize,
    ) -> bool {
        crate::stack_guard!(false);
        let mut k = BigInt::one();
        for &rid in div_rows.iter().chain(mod_rows.iter()) {
            let m = self.rows[rid].modulus.abs();
            if m.is_zero() {
                return false;
            }
            k = lcm_bigint(&k, &m);
            if k.bits() > MAX_COEFF_BITS {
                return false;
            }
        }

        let x_val = self.var_values[x].clone();
        if !x_val.is_integer() {
            return false;
        }
        let z_int = mod_euclid(x_val.numer(), &k);
        let y_int = div_euclid(x_val.numer(), &k);
        let z_var = self.add_var(BigRational::from_integer(z_int.clone()), true, true);
        let y_var = self.add_var(BigRational::from_integer(y_int), true, true);
        let k_rat = BigRational::from_integer(k.clone());
        let one_rat = BigRational::one();

        let special_set: FxHashSet<usize> =
            div_rows.iter().chain(mod_rows.iter()).copied().collect();

        // Scale each div row so its modulus equals `K`, and mark special rows
        // inactive while rewriting other rows.
        for &rid in div_rows {
            let scale = &k / &self.rows[rid].modulus;
            if !self.scale_row(rid, &BigRational::from_integer(scale)) {
                return false;
            }
            self.rows[rid].alive = false;
        }
        for &rid in mod_rows {
            self.rows[rid].alive = false;
        }

        // Replace `x -> K*y + z` in all remaining rows.
        for &rid in live_ids {
            if special_set.contains(&rid) || !self.rows[rid].alive {
                continue;
            }
            if !self.replace_var_linear2(rid, x, &k_rat, y_var, &one_rat, z_var) {
                return false;
            }
            self.normalize_row(rid);
        }

        // Bounds on `z`: `0 <= z <= K - 1`.
        if self.add_lower_bound(z_var, BigRational::zero()).is_none()
            || self
                .add_upper_bound(z_var, BigRational::from_integer(&k - BigInt::one()))
                .is_none()
        {
            return false;
        }

        let mut def_vars_to_project: Vec<usize> = Vec::new();

        for &rid in div_rows {
            let a = self.get_coeff(rid, x);
            if !a.is_integer() {
                return false;
            }
            let b_vars: Vec<VarCoeff> = self.rows[rid]
                .vars
                .iter()
                .filter(|vc| vc.id != x)
                .cloned()
                .collect();
            let b_coeff = self.rows[rid].coeff.clone();
            let v = self.rows[rid].def_var;

            let b_val = self.eval_lin(&b_vars, &b_coeff);
            if !b_val.is_integer() {
                return false;
            }

            let (w_var, div_offset) = if k.is_one() {
                (None, b_coeff.clone())
            } else if b_vars.is_empty() {
                if !b_coeff.is_integer() {
                    return false;
                }
                (
                    None,
                    BigRational::from_integer(div_euclid(b_coeff.numer(), &k)),
                )
            } else {
                let Some(w) = self.add_div(b_vars.clone(), b_coeff.clone(), k.clone(), true) else {
                    return false;
                };
                (Some(w), BigRational::zero())
            };

            let b_mod_k = mod_euclid(b_val.numer(), &k);
            let k_carry = div_euclid(&(a.numer() * &z_int + &b_mod_k), &k);
            let k_carry_rat = BigRational::from_integer(k_carry.clone());

            // `-v + a*y + w + k_carry + div_offset = 0`
            let mut eq_vars = vec![
                VarCoeff {
                    id: v,
                    coeff: -BigRational::one(),
                },
                VarCoeff {
                    id: y_var,
                    coeff: a.clone(),
                },
            ];
            if let Some(w) = w_var {
                eq_vars.push(VarCoeff {
                    id: w,
                    coeff: BigRational::one(),
                });
            } else if k.is_one() {
                eq_vars.extend(b_vars.iter().cloned());
            }
            if self
                .add_constraint(eq_vars, &k_carry_rat + &div_offset, RowKind::Eq)
                .is_none()
            {
                return false;
            }

            let (u_var, mod_offset) = if k.is_one() {
                (None, BigRational::zero())
            } else if b_vars.is_empty() {
                (
                    None,
                    BigRational::from_integer(mod_euclid(b_coeff.numer(), &k)),
                )
            } else {
                let Some(u) = self.add_mod(b_vars, b_coeff, k.clone(), true) else {
                    return false;
                };
                (Some(u), BigRational::zero())
            };

            // `a*z + (b mod K) <= (k_carry + 1)*K - 1`
            let mut hi_vars = vec![VarCoeff {
                id: z_var,
                coeff: a.clone(),
            }];
            if let Some(u) = u_var {
                hi_vars.push(VarCoeff {
                    id: u,
                    coeff: BigRational::one(),
                });
            }
            let hi_const = BigRational::one()
                - BigRational::from_integer(&k * (&k_carry + BigInt::one()))
                + &mod_offset;
            if self
                .add_constraint(hi_vars.clone(), hi_const, RowKind::Le)
                .is_none()
            {
                return false;
            }

            // `-a*z - (b mod K) + k_carry*K <= 0`
            let lo_vars: Vec<VarCoeff> = hi_vars
                .into_iter()
                .map(|vc| VarCoeff {
                    id: vc.id,
                    coeff: -vc.coeff,
                })
                .collect();
            let lo_const = BigRational::from_integer(&k * &k_carry) - &mod_offset;
            if self
                .add_constraint(lo_vars, lo_const, RowKind::Le)
                .is_none()
            {
                return false;
            }

            def_vars_to_project.push(v);
        }

        for &rid in mod_rows {
            let a = self.get_coeff(rid, x);
            if !a.is_integer() {
                return false;
            }
            let r_mod = self.rows[rid].modulus.clone();
            let b_vars: Vec<VarCoeff> = self.rows[rid]
                .vars
                .iter()
                .filter(|vc| vc.id != x)
                .cloned()
                .collect();
            let b_coeff = self.rows[rid].coeff.clone();
            let v = self.rows[rid].def_var;
            let v_val = self.var_values[v].clone();

            let (w_var, mod_offset) = if b_vars.is_empty() || r_mod.is_one() {
                if !b_coeff.is_integer() {
                    return false;
                }
                (
                    None,
                    BigRational::from_integer(mod_euclid(b_coeff.numer(), &r_mod)),
                )
            } else {
                let Some(w) = self.add_mod(b_vars, b_coeff, r_mod.clone(), true) else {
                    return false;
                };
                (Some(w), BigRational::zero())
            };

            let w_val = match w_var {
                Some(w) => self.var_values[w].clone(),
                None => mod_offset.clone(),
            };
            let z_rat = BigRational::from_integer(z_int.clone());
            let shift = &v_val - &a * &z_rat - &w_val;

            // `-v + a*z + w + shift + mod_offset = 0` and `0 <= v <= r_mod - 1`
            let mut eq_vars = vec![
                VarCoeff {
                    id: v,
                    coeff: -BigRational::one(),
                },
                VarCoeff {
                    id: z_var,
                    coeff: a,
                },
            ];
            if let Some(w) = w_var {
                eq_vars.push(VarCoeff {
                    id: w,
                    coeff: BigRational::one(),
                });
            }
            if self
                .add_constraint(eq_vars, &shift + &mod_offset, RowKind::Eq)
                .is_none()
            {
                return false;
            }
            if self.add_lower_bound(v, BigRational::zero()).is_none()
                || self
                    .add_upper_bound(v, BigRational::from_integer(&r_mod - BigInt::one()))
                    .is_none()
            {
                return false;
            }
            def_vars_to_project.push(v);
        }

        for v in def_vars_to_project {
            if !self.project_var(v, depth + 1) {
                return false;
            }
        }
        if !self.project_var(z_var, depth + 1) {
            return false;
        }
        self.project_var(y_var, depth + 1)
    }
}

/// Output of linear arithmetic projection.
pub(super) struct Proj {
    pub(super) literals: Vec<TermId>,
    pub(super) eliminated: Vec<Spur>,
    pub(super) remaining: Vec<Spur>,
}

/// Linearize `literals` into an [`Mbo`] tableau, project as many arithmetic
/// variables in `target_vars` as can be eliminated soundly, and materialize
/// the projected literals together with untouched residue literals.
pub(super) fn project(
    tm: &mut TermManager,
    literals: &[TermId],
    target_vars: &[Spur],
    model: &Model,
) -> Proj {
    let target_set: FxHashSet<Spur> = target_vars.iter().copied().collect();
    let mut mbo = Mbo::new();
    let mut term_to_var: FxHashMap<TermId, usize> = FxHashMap::default();
    let mut var_to_term: Vec<Option<TermId>> = Vec::new();
    let mut eval_memo: FxHashMap<TermId, Option<EvalVal>> = FxHashMap::default();

    let mut residue: Vec<TermId> = Vec::new();
    let mut linearized_lits: Vec<TermId> = Vec::new();

    for &lit in literals {
        let snap_mbo = mbo.clone();
        let snap_t2v = term_to_var.clone();
        let snap_v2t = var_to_term.clone();
        if linearize_literal(
            lit,
            tm,
            model,
            &mut eval_memo,
            &mut mbo,
            &mut term_to_var,
            &mut var_to_term,
        ) {
            linearized_lits.push(lit);
        } else {
            mbo = snap_mbo;
            term_to_var = snap_t2v;
            var_to_term = snap_v2t;
            residue.push(lit);
        }
    }

    // Collect every variable that occurs in `residue` or inside an opaque
    // non-variable subterm of a linearized row: such variables cannot be
    // eliminated by linear arithmetic projection alone.
    let mut blocked: FxHashSet<Spur> = FxHashSet::default();
    for &lit in &residue {
        collect_spurs(lit, tm, &mut blocked);
    }
    for (var_id, maybe_term) in var_to_term.iter().enumerate() {
        let Some(t) = *maybe_term else {
            continue;
        };
        let Some(node) = tm.get(t) else {
            continue;
        };
        let is_plain_target = matches!(node.kind, TermKind::Var(s) if target_set.contains(&s));
        let is_pure_mod_div = mbo.rows.iter().any(|r| {
            r.alive && matches!(r.kind, RowKind::Mod | RowKind::Div) && r.def_var == var_id
        });
        if !is_plain_target && !is_pure_mod_div {
            collect_spurs(t, tm, &mut blocked);
        }
    }

    // Map each target Spur to its variable id in `mbo` (if it occurs in any
    // linearized row).
    let mut spur_to_mbo_var: FxHashMap<Spur, usize> = FxHashMap::default();
    for (&term_id, &var_id) in &term_to_var {
        if let Some(node) = tm.get(term_id)
            && let TermKind::Var(spur) = node.kind
            && target_set.contains(&spur)
        {
            spur_to_mbo_var.insert(spur, var_id);
        }
    }

    // Order variables to project: prefer variables with an equality row first
    // (exact substitution shrinks the tableau), then variables with fewest rows.
    let mut ordered_targets: Vec<Spur> = target_vars.to_vec();
    ordered_targets.sort_by_key(|spur| {
        let Some(&vid) = spur_to_mbo_var.get(spur) else {
            return (0usize, 0usize);
        };
        let mut has_eq = false;
        let mut count = 0usize;
        let mut seen = FxHashSet::default();
        for &rid in &mbo.var_to_rows[vid] {
            if seen.insert(rid) && mbo.rows[rid].alive && !mbo.get_coeff(rid, vid).is_zero() {
                count += 1;
                if mbo.rows[rid].kind == RowKind::Eq {
                    has_eq = true;
                }
            }
        }
        (if has_eq { 1 } else { 2 }, count)
    });

    let mut eliminated: Vec<Spur> = Vec::new();
    let mut remaining: Vec<Spur> = Vec::new();

    for spur in ordered_targets {
        if blocked.contains(&spur) {
            remaining.push(spur);
            continue;
        }
        let Some(&var_id) = spur_to_mbo_var.get(&spur) else {
            // Does not appear in `residue` or in any linearized row: trivially eliminated.
            eliminated.push(spur);
            continue;
        };

        let snapshot = mbo.clone();
        if mbo.project_var(var_id, 0) {
            eliminated.push(spur);
        } else {
            mbo = snapshot;
            remaining.push(spur);
        }
    }

    // Materialize live rows back to `TermId`s. If materialization fails (e.g.
    // a Real constant overflows `Rational64`), fall back cleanly to the
    // original literals with no arithmetic variables eliminated.
    let Some(projected_lits) = materialize_rows(&mbo, &var_to_term, tm) else {
        return Proj {
            literals: literals.to_vec(),
            eliminated: Vec::new(),
            remaining: target_vars.to_vec(),
        };
    };

    let mut out_lits = projected_lits;
    out_lits.extend(residue);

    Proj {
        literals: out_lits,
        eliminated,
        remaining,
    }
}

/// Linearize one arithmetic literal into `mbo`. Returns `false` if the literal
/// is outside the linear fragment (e.g. nonlinear product, non-arithmetic atom,
/// unexpanded `ite`, or `!=` without a satisfying model).
fn linearize_literal(
    lit: TermId,
    tm: &TermManager,
    model: &Model,
    eval_memo: &mut FxHashMap<TermId, Option<EvalVal>>,
    mbo: &mut Mbo,
    term_to_var: &mut FxHashMap<TermId, usize>,
    var_to_term: &mut Vec<Option<TermId>>,
) -> bool {
    let Some(mut node) = tm.get(lit) else {
        return false;
    };
    let mut negated = false;
    while let TermKind::Not(inner) = node.kind {
        negated = !negated;
        let Some(next) = tm.get(inner) else {
            return false;
        };
        node = next;
    }

    // Direct divisibility recognition: `(= (mod expr k) 0)`, `(= 0 (mod expr k))`,
    // `(<= (mod expr k) 0)`, or `(>= 0 (mod expr k))` for `k > 0` (Euclidean mod
    // is always non-negative).
    if !negated
        && let Some((mod_arg, k)) = match node.kind {
            TermKind::Eq(a, b) => match_mod_zero(a, b, tm).or_else(|| match_mod_zero(b, a, tm)),
            TermKind::Le(a, b) => match_mod_zero(a, b, tm),
            TermKind::Ge(a, b) => match_mod_zero(b, a, tm),
            _ => None,
        }
    {
        let mut acc: FxHashMap<usize, BigRational> = FxHashMap::default();
        let mut c = BigRational::zero();
        if linearize_expr(
            mod_arg,
            BigRational::one(),
            tm,
            model,
            eval_memo,
            mbo,
            term_to_var,
            var_to_term,
            &mut acc,
            &mut c,
        ) {
            let vars = acc_to_vec(acc);
            if c.is_integer()
                && vars
                    .iter()
                    .all(|vc| mbo.var_is_int[vc.id] && vc.coeff.is_integer())
            {
                return mbo.add_divides(vars, c, k).is_some();
            }
        }
    }

    let (lhs, rhs, kind) = match node.kind {
        TermKind::Le(a, b) => {
            if negated {
                (b, a, RowKind::Lt)
            } else {
                (a, b, RowKind::Le)
            }
        }
        TermKind::Lt(a, b) => {
            if negated {
                (b, a, RowKind::Le)
            } else {
                (a, b, RowKind::Lt)
            }
        }
        TermKind::Ge(a, b) => {
            if negated {
                (a, b, RowKind::Lt)
            } else {
                (b, a, RowKind::Le)
            }
        }
        TermKind::Gt(a, b) => {
            if negated {
                (a, b, RowKind::Le)
            } else {
                (b, a, RowKind::Lt)
            }
        }
        TermKind::Eq(a, b) => {
            let sort = tm.get(a).map(|t| t.sort);
            if sort != Some(tm.sorts.int_sort) && sort != Some(tm.sorts.real_sort) {
                return false;
            }
            if !negated {
                (a, b, RowKind::Eq)
            } else {
                // Turn `a != b` into `a < b` or `b < a` using `model`.
                let Some(va) = eval_term(a, tm, model, eval_memo).and_then(|v| v.arith().cloned())
                else {
                    return false;
                };
                let Some(vb) = eval_term(b, tm, model, eval_memo).and_then(|v| v.arith().cloned())
                else {
                    return false;
                };
                if va < vb {
                    (a, b, RowKind::Lt)
                } else if va > vb {
                    (b, a, RowKind::Lt)
                } else {
                    return false;
                }
            }
        }
        _ => return false,
    };

    let mut acc: FxHashMap<usize, BigRational> = FxHashMap::default();
    let mut c = BigRational::zero();
    if !linearize_expr(
        lhs,
        BigRational::one(),
        tm,
        model,
        eval_memo,
        mbo,
        term_to_var,
        var_to_term,
        &mut acc,
        &mut c,
    ) {
        return false;
    }
    if !linearize_expr(
        rhs,
        -BigRational::one(),
        tm,
        model,
        eval_memo,
        mbo,
        term_to_var,
        var_to_term,
        &mut acc,
        &mut c,
    ) {
        return false;
    }

    let vars = acc_to_vec(acc);
    mbo.add_constraint(vars, c, kind).is_some()
}

fn match_mod_zero(a: TermId, b: TermId, tm: &TermManager) -> Option<(TermId, BigInt)> {
    let b_node = tm.get(b)?;
    if !matches!(&b_node.kind, TermKind::IntConst(n) if n.is_zero()) {
        return None;
    }
    let a_node = tm.get(a)?;
    if let TermKind::Mod(arg, m_term) = a_node.kind
        && let Some(m_node) = tm.get(m_term)
        && let TermKind::IntConst(k) = &m_node.kind
        && k.is_positive()
    {
        return Some((arg, k.clone()));
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn linearize_expr(
    root: TermId,
    scale: BigRational,
    tm: &TermManager,
    model: &Model,
    eval_memo: &mut FxHashMap<TermId, Option<EvalVal>>,
    mbo: &mut Mbo,
    term_to_var: &mut FxHashMap<TermId, usize>,
    var_to_term: &mut Vec<Option<TermId>>,
    acc: &mut FxHashMap<usize, BigRational>,
    constant: &mut BigRational,
) -> bool {
    crate::stack_guard!(false);
    // Explicit stack of `(term, multiplier)` for iterative traversal.
    let mut stack: Vec<(TermId, BigRational)> = vec![(root, scale)];

    while let Some((id, mul)) = stack.pop() {
        if mul.is_zero() {
            continue;
        }
        if let Some(&vid) = term_to_var.get(&id) {
            *acc.entry(vid).or_insert_with(BigRational::zero) += mul;
            continue;
        }
        let Some(node) = tm.get(id) else {
            return false;
        };
        match &node.kind {
            TermKind::IntConst(n) => {
                *constant += mul * BigRational::from_integer(n.clone());
            }
            TermKind::RealConst(r) => {
                *constant += mul * rat64(*r);
            }
            TermKind::Neg(a) => {
                stack.push((*a, -mul));
            }
            TermKind::Add(args) => {
                for &a in args.iter().rev() {
                    stack.push((a, mul.clone()));
                }
            }
            TermKind::Sub(a, b) => {
                stack.push((*b, -mul.clone()));
                stack.push((*a, mul));
            }
            TermKind::Mul(args) => {
                let mut const_prod = BigRational::one();
                let mut nonconst: Option<TermId> = None;
                for &a in args {
                    if let Some(c) = const_rational(a, tm) {
                        const_prod *= c;
                    } else if nonconst.is_none() {
                        nonconst = Some(a);
                    } else {
                        // Nonlinear product of two non-constant factors.
                        return false;
                    }
                }
                match nonconst {
                    Some(t) => stack.push((t, mul * const_prod)),
                    None => *constant += mul * const_prod,
                }
            }
            TermKind::Div(a, b) => {
                if node.sort == tm.sorts.real_sort {
                    let Some(c) = const_rational(*b, tm) else {
                        return false;
                    };
                    if c.is_zero() {
                        return false;
                    }
                    stack.push((*a, mul / c));
                } else if node.sort == tm.sorts.int_sort {
                    let Some(k) = const_pos_int(*b, tm) else {
                        return false;
                    };
                    let mut inner_acc: FxHashMap<usize, BigRational> = FxHashMap::default();
                    let mut inner_c = BigRational::zero();
                    if !linearize_expr(
                        *a,
                        BigRational::one(),
                        tm,
                        model,
                        eval_memo,
                        mbo,
                        term_to_var,
                        var_to_term,
                        &mut inner_acc,
                        &mut inner_c,
                    ) {
                        return false;
                    }
                    let inner_vars = acc_to_vec(inner_acc);
                    if !inner_c.is_integer()
                        || !inner_vars
                            .iter()
                            .all(|vc| mbo.var_is_int[vc.id] && vc.coeff.is_integer())
                    {
                        return false;
                    }
                    let has_m = inner_vars.iter().all(|vc| mbo.var_has_model[vc.id]);
                    let Some(vid) = mbo.add_div(inner_vars, inner_c, k, has_m) else {
                        return false;
                    };
                    ensure_var_slot(var_to_term, vid, Some(id));
                    term_to_var.insert(id, vid);
                    *acc.entry(vid).or_insert_with(BigRational::zero) += mul;
                } else {
                    return false;
                }
            }
            TermKind::Mod(a, b) => {
                let Some(k) = const_pos_int(*b, tm) else {
                    return false;
                };
                let mut inner_acc: FxHashMap<usize, BigRational> = FxHashMap::default();
                let mut inner_c = BigRational::zero();
                if !linearize_expr(
                    *a,
                    BigRational::one(),
                    tm,
                    model,
                    eval_memo,
                    mbo,
                    term_to_var,
                    var_to_term,
                    &mut inner_acc,
                    &mut inner_c,
                ) {
                    return false;
                }
                let inner_vars = acc_to_vec(inner_acc);
                if !inner_c.is_integer()
                    || !inner_vars
                        .iter()
                        .all(|vc| mbo.var_is_int[vc.id] && vc.coeff.is_integer())
                {
                    return false;
                }
                let has_m = inner_vars.iter().all(|vc| mbo.var_has_model[vc.id]);
                let Some(vid) = mbo.add_mod(inner_vars, inner_c, k, has_m) else {
                    return false;
                };
                ensure_var_slot(var_to_term, vid, Some(id));
                term_to_var.insert(id, vid);
                *acc.entry(vid).or_insert_with(BigRational::zero) += mul;
            }
            TermKind::Ite(..) => {
                // Unexpanded arithmetic `ite`: keep literal in residue.
                return false;
            }
            _ => {
                // Plain variable or opaque arithmetic atom (e.g. UF / array select).
                let is_int = node.sort == tm.sorts.int_sort;
                let is_real = node.sort == tm.sorts.real_sort;
                if !is_int && !is_real {
                    return false;
                }
                let (val, has_m) =
                    match eval_term(id, tm, model, eval_memo).and_then(|v| v.arith().cloned()) {
                        Some(v) if !is_int || v.is_integer() => (v, true),
                        _ => (BigRational::zero(), false),
                    };
                let vid = mbo.add_var(val, is_int, has_m);
                ensure_var_slot(var_to_term, vid, Some(id));
                term_to_var.insert(id, vid);
                *acc.entry(vid).or_insert_with(BigRational::zero) += mul;
            }
        }
    }

    true
}

fn ensure_var_slot(var_to_term: &mut Vec<Option<TermId>>, vid: usize, val: Option<TermId>) {
    if var_to_term.len() <= vid {
        var_to_term.resize(vid + 1, None);
    }
    var_to_term[vid] = val;
}

fn const_rational(id: TermId, tm: &TermManager) -> Option<BigRational> {
    crate::stack_guard!(None);
    let node = tm.get(id)?;
    match &node.kind {
        TermKind::IntConst(n) => Some(BigRational::from_integer(n.clone())),
        TermKind::RealConst(r) => Some(rat64(*r)),
        TermKind::Neg(a) => const_rational(*a, tm).map(|r| -r),
        TermKind::Div(a, b) if node.sort == tm.sorts.real_sort => {
            let ca = const_rational(*a, tm)?;
            let cb = const_rational(*b, tm)?;
            if cb.is_zero() { None } else { Some(ca / cb) }
        }
        _ => None,
    }
}

fn const_pos_int(id: TermId, tm: &TermManager) -> Option<BigInt> {
    let node = tm.get(id)?;
    match &node.kind {
        TermKind::IntConst(n) if n.is_positive() => Some(n.clone()),
        _ => None,
    }
}

fn acc_to_vec(acc: FxHashMap<usize, BigRational>) -> Vec<VarCoeff> {
    let mut vars: Vec<VarCoeff> = acc
        .into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(id, coeff)| VarCoeff { id, coeff })
        .collect();
    vars.sort_by_key(|vc| vc.id);
    vars
}

fn collect_spurs(root: TermId, tm: &TermManager, out: &mut FxHashSet<Spur>) {
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = tm.get(id) else {
            continue;
        };
        if let TermKind::Var(spur) = node.kind {
            out.insert(spur);
            continue;
        }
        stack.extend(crate::ast::traversal::get_children(&node.kind));
    }
}

/// Materialize all live constraint rows back into `TermId`s.
fn materialize_rows(
    mbo: &Mbo,
    var_to_term: &[Option<TermId>],
    tm: &mut TermManager,
) -> Option<Vec<TermId>> {
    // Collect live `Mod`/`Div` definition rows by their defined variable id.
    let mut def_rows: FxHashMap<usize, usize> = FxHashMap::default();
    for (rid, r) in mbo.rows.iter().enumerate() {
        if r.alive && matches!(r.kind, RowKind::Mod | RowKind::Div) {
            def_rows.insert(r.def_var, rid);
        }
    }

    let mut term_cache: FxHashMap<usize, TermId> = FxHashMap::default();
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();

    for r in &mbo.rows {
        if !r.alive || matches!(r.kind, RowKind::Mod | RowKind::Div) {
            continue;
        }
        if r.vars.is_empty() {
            let holds = match r.kind {
                RowKind::Le => !r.coeff.is_positive(),
                RowKind::Lt => r.coeff.is_negative(),
                RowKind::Eq => r.coeff.is_zero(),
                RowKind::Divides => {
                    r.coeff.is_integer() && mod_euclid(r.coeff.numer(), &r.modulus).is_zero()
                }
                _ => true,
            };
            if !holds {
                return Some(vec![tm.mk_false()]);
            }
            continue;
        }

        let lit = materialize_one_row(r, mbo, var_to_term, &def_rows, &mut term_cache, tm)?;
        if lit == tm.mk_true() {
            continue;
        }
        if seen.insert(lit) {
            out.push(lit);
        }
    }

    Some(out)
}

fn resolve_var_term(
    vid: usize,
    mbo: &Mbo,
    var_to_term: &[Option<TermId>],
    def_rows: &FxHashMap<usize, usize>,
    cache: &mut FxHashMap<usize, TermId>,
    tm: &mut TermManager,
    depth: usize,
) -> Option<TermId> {
    crate::stack_guard!(None);
    if depth > 32 {
        return None;
    }
    if let Some(&t) = cache.get(&vid) {
        return Some(t);
    }
    if let Some(&rid) = def_rows.get(&vid) {
        let r = &mbo.rows[rid];
        let expr = build_sum_int(
            &r.vars,
            &r.coeff,
            mbo,
            var_to_term,
            def_rows,
            cache,
            tm,
            depth + 1,
        )?;
        let m_term = tm.mk_int(r.modulus.clone());
        let t = match r.kind {
            RowKind::Mod => tm.mk_mod(expr, m_term),
            RowKind::Div => tm.mk_div(expr, m_term),
            _ => return None,
        };
        cache.insert(vid, t);
        return Some(t);
    }
    let t = var_to_term.get(vid).copied().flatten()?;
    cache.insert(vid, t);
    Some(t)
}

fn materialize_one_row(
    row: &Row,
    mbo: &Mbo,
    var_to_term: &[Option<TermId>],
    def_rows: &FxHashMap<usize, usize>,
    cache: &mut FxHashMap<usize, TermId>,
    tm: &mut TermManager,
) -> Option<TermId> {
    if row.kind == RowKind::Divides {
        let m = row.modulus.abs();
        if m.is_zero() || m.is_one() {
            return Some(tm.mk_true());
        }
        // Flatten any nested `Mod` definition variable whose modulus is a
        // multiple of `m`: since `m | m_inner`, `(expr mod m_inner) ≡ expr (mod m)`.
        let mut flat_acc: FxHashMap<usize, BigInt> = FxHashMap::default();
        let mut flat_c = if row.coeff.is_integer() {
            row.coeff.numer().clone()
        } else {
            return None;
        };
        let mut stack: Vec<(usize, BigInt)> = Vec::with_capacity(row.vars.len());
        for vc in &row.vars {
            if !vc.coeff.is_integer() {
                return None;
            }
            stack.push((vc.id, vc.coeff.numer().clone()));
        }
        let mut expand_steps = 0usize;
        while let Some((vid, mult)) = stack.pop() {
            let mult_mod = mod_euclid(&mult, &m);
            if mult_mod.is_zero() {
                continue;
            }
            if expand_steps < 64
                && let Some(&rid) = def_rows.get(&vid)
                && mbo.rows[rid].kind == RowKind::Mod
                && !mbo.rows[rid].modulus.is_zero()
                && mod_euclid(&mbo.rows[rid].modulus, &m).is_zero()
                && mbo.rows[rid].coeff.is_integer()
                && mbo.rows[rid].vars.iter().all(|v| v.coeff.is_integer())
            {
                expand_steps += 1;
                flat_c += &mult_mod * mbo.rows[rid].coeff.numer();
                for inner in &mbo.rows[rid].vars {
                    stack.push((inner.id, &mult_mod * inner.coeff.numer()));
                }
            } else {
                *flat_acc.entry(vid).or_insert_with(BigInt::zero) += mult_mod;
            }
        }

        // Reduce every coefficient and constant modulo `m`.
        let mut reduced_pairs: Vec<(usize, BigInt)> = flat_acc
            .into_iter()
            .map(|(id, c)| (id, mod_euclid(&c, &m)))
            .filter(|(_, c)| !c.is_zero())
            .collect();
        reduced_pairs.sort_by_key(|(id, _)| *id);
        let mut c_rem = mod_euclid(&flat_c, &m);
        if reduced_pairs.is_empty() {
            return Some(tm.mk_bool(c_rem.is_zero()));
        }
        // If negating the congruence mod `m` makes the leading coefficient
        // smaller (e.g. `999*x + 998 ≡ 0 (mod 1000)` -> `x + 2 ≡ 0 (mod 1000)`),
        // negate every term mod `m` (`m | e` iff `m | -e`).
        let neg_lead = mod_euclid(&(-&reduced_pairs[0].1), &m);
        if neg_lead < reduced_pairs[0].1 {
            for (_, c) in &mut reduced_pairs {
                *c = mod_euclid(&(-c.clone()), &m);
            }
            c_rem = mod_euclid(&(-c_rem), &m);
        }

        let reduced_vars: Vec<VarCoeff> = reduced_pairs
            .into_iter()
            .map(|(id, c)| VarCoeff {
                id,
                coeff: BigRational::from_integer(c),
            })
            .collect();
        let expr = build_sum_int(
            &reduced_vars,
            &BigRational::from_integer(c_rem),
            mbo,
            var_to_term,
            def_rows,
            cache,
            tm,
            0,
        )?;
        let m_term = tm.mk_int(m);
        let zero = tm.mk_int(0);
        let mod_term = tm.mk_mod(expr, m_term);
        return Some(tm.mk_eq(mod_term, zero));
    }

    // Clear denominators and divide out integer GCD so constants stay small.
    let mut lcm_den = row.coeff.denom().clone();
    for vc in &row.vars {
        lcm_den = lcm_bigint(&lcm_den, vc.coeff.denom());
    }
    let scale = BigRational::from_integer(lcm_den);
    let mut int_vars: Vec<(usize, BigInt)> = row
        .vars
        .iter()
        .map(|vc| (vc.id, (&vc.coeff * &scale).to_integer()))
        .collect();
    let mut int_c = (&row.coeff * &scale).to_integer();

    let mut g = int_c.abs();
    for (_, coeff) in &int_vars {
        g = gcd_bigint(&g, coeff);
    }
    if g > BigInt::one() {
        for (_, coeff) in &mut int_vars {
            *coeff /= &g;
        }
        int_c /= &g;
    }

    let is_real_row = int_vars.iter().any(|(vid, _)| !mbo.var_is_int[*vid]);

    // Split `Σ c_i v_i + c ⋈ 0` into `pos_side ⋈ neg_side` where every
    // coefficient on both sides is strictly positive.
    let mut lhs_terms: Vec<TermId> = Vec::new();
    let mut rhs_terms: Vec<TermId> = Vec::new();
    for (vid, coeff) in &int_vars {
        let var_term = resolve_var_term(*vid, mbo, var_to_term, def_rows, cache, tm, 0)?;
        if coeff.is_positive() {
            lhs_terms.push(scale_term(var_term, coeff, is_real_row, tm)?);
        } else {
            let abs_c = coeff.abs();
            rhs_terms.push(scale_term(var_term, &abs_c, is_real_row, tm)?);
        }
    }

    if int_c.is_positive() {
        lhs_terms.push(mk_arith_int(&int_c, is_real_row, tm)?);
    } else if int_c.is_negative() {
        rhs_terms.push(mk_arith_int(&int_c.abs(), is_real_row, tm)?);
    }

    let lhs = join_sum(lhs_terms, is_real_row, tm);
    let rhs = join_sum(rhs_terms, is_real_row, tm);

    let lit = match row.kind {
        RowKind::Le => tm.mk_le(lhs, rhs),
        RowKind::Lt => tm.mk_lt(lhs, rhs),
        RowKind::Eq => tm.mk_eq(lhs, rhs),
        _ => return None,
    };
    Some(lit)
}

#[allow(clippy::too_many_arguments)]
fn build_sum_int(
    vars: &[VarCoeff],
    coeff: &BigRational,
    mbo: &Mbo,
    var_to_term: &[Option<TermId>],
    def_rows: &FxHashMap<usize, usize>,
    cache: &mut FxHashMap<usize, TermId>,
    tm: &mut TermManager,
    depth: usize,
) -> Option<TermId> {
    let mut terms: Vec<TermId> = Vec::with_capacity(vars.len() + 1);
    for vc in vars {
        if !vc.coeff.is_integer() {
            return None;
        }
        let vt = resolve_var_term(vc.id, mbo, var_to_term, def_rows, cache, tm, depth)?;
        let c = vc.coeff.numer();
        if c.is_one() {
            terms.push(vt);
        } else if *c == -BigInt::one() {
            terms.push(tm.mk_neg(vt));
        } else {
            let ct = tm.mk_int(c.clone());
            terms.push(tm.mk_mul([ct, vt]));
        }
    }
    if !coeff.is_zero() {
        if !coeff.is_integer() {
            return None;
        }
        terms.push(tm.mk_int(coeff.numer().clone()));
    }
    Some(join_sum(terms, false, tm))
}

fn mk_arith_int(n: &BigInt, is_real: bool, tm: &mut TermManager) -> Option<TermId> {
    if is_real {
        let i = n.to_i64()?;
        Some(tm.mk_real(Rational64::from_integer(i)))
    } else {
        Some(tm.mk_int(n.clone()))
    }
}

fn scale_term(t: TermId, coeff: &BigInt, is_real: bool, tm: &mut TermManager) -> Option<TermId> {
    if coeff.is_one() {
        return Some(t);
    }
    let c = mk_arith_int(coeff, is_real, tm)?;
    Some(tm.mk_mul([c, t]))
}

fn join_sum(terms: Vec<TermId>, is_real: bool, tm: &mut TermManager) -> TermId {
    match terms.len() {
        0 => {
            if is_real {
                tm.mk_real(Rational64::from_integer(0))
            } else {
                tm.mk_int(0)
            }
        }
        1 => terms[0],
        _ => tm.mk_add(terms),
    }
}
