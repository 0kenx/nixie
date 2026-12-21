//! Global guidance (CAV 2020 Subsumer / ray convex-hull extrapolation) for Spacer.
//!
//! Local PDR generalization (`MIC`) can only drop literals that already appear
//! in a blocking cube, so counting loops like `x1 <= k ∧ x3 >= k+1` (`k = 0, 1,
//! 2, …`) diverge linearly without synthesizing relational invariants such as
//! `x1 - x3 <= -1`.
//!
//! This module parses blocking cubes into normalized primitive linear
//! inequalities `a · x <= b` plus residual (Boolean / non-linear) literals and
//! detects shifted cube pairs `(C_old, C_new)` sharing the same structure:
//!
//! 1. **Ray convex hull (2-literal opposite-shift subsumer)**: when two linear
//!    bounds shift in opposite directions (`Δ_i > 0`, `Δ_j < 0`), forms the
//!    minimal positive integer combination `m_i (a_i · x <= b_i) + m_j (a_j · x <= b_j)`
//!    that eliminates the step parameter (`m_i Δ_i + m_j Δ_j = 0`), emitting
//!    both the pure relational cube and the ray-guarded cube retaining the
//!    shrinking bound `a_j · x <= max(b_j_old, b_j_new)`.
//! 2. **Single-bound widening**: when a single bound relaxes toward `Init`,
//!    proposes dropping it or jumping to the `Init`-model boundary / midpoint.
//!
//! Every conjecture is checked for initiation and consecution by the caller
//! before entering any frame, so soundness never depends on heuristics here.

use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::tactic::MbpModel;
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

#[inline]
fn bi_zero() -> BigInt {
    BigInt::from(0)
}

#[inline]
fn bi_one() -> BigInt {
    BigInt::from(1)
}

#[inline]
fn br_zero() -> BigRational {
    BigRational::from_integer(bi_zero())
}

#[inline]
fn br_one() -> BigRational {
    BigRational::from_integer(bi_one())
}

#[inline]
fn bi_abs(x: &BigInt) -> BigInt {
    if *x < bi_zero() { -x } else { x.clone() }
}

#[inline]
fn bi_to_i64(x: &BigInt) -> Option<i64> {
    i64::try_from(x).ok()
}

fn bi_gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let mut x = bi_abs(a);
    let mut y = bi_abs(b);
    let zero = bi_zero();
    while y != zero {
        let r = &x % &y;
        x = y;
        y = r;
    }
    x
}

fn bi_lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let zero = bi_zero();
    if *a == zero || *b == zero {
        return zero;
    }
    let g = bi_gcd(a, b);
    bi_abs(a) / g * bi_abs(b)
}

/// Maximum number of variables in a synthesized linear combination.
const MAX_COMB_VARS: usize = 4;
/// Maximum positive integer multiplier when combining two shifted bounds.
const MAX_MULTIPLIER: i64 = 32;
/// Maximum absolute coefficient magnitude in synthesized inequalities.
const MAX_COEFF_ABS: i64 = 1_000_000;
/// Maximum number of recent cubes stored per predicate.
pub(super) const MAX_HISTORY_PER_PRED: usize = 48;
/// Maximum number of conjectures emitted per newly learned lemma.
const MAX_CONJECTURES_PER_LEMMA: usize = 4;

/// A normalized linear inequality `∑ c_k x_k ≤ rhs` (or `< rhs` for reals).
///
/// `terms` is sorted by `TermId::raw()`, non-empty, and primitive (integer
/// coefficients with `gcd(|c_k|) == 1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct LinearForm {
    pub(super) terms: Vec<(TermId, BigInt)>,
    pub(super) rhs: BigRational,
    pub(super) strict: bool,
    pub(super) is_int: bool,
}

impl LinearForm {
    /// Same direction vector, sort, and strictness (differing only in `rhs`).
    fn same_direction(&self, other: &Self) -> bool {
        self.is_int == other.is_int && self.strict == other.strict && self.terms == other.terms
    }

    /// True iff `other.terms` is the exact negation `-self.terms`.
    fn is_opposite_direction(&self, other: &Self) -> bool {
        if self.terms.len() != other.terms.len() {
            return false;
        }
        self.terms
            .iter()
            .zip(other.terms.iter())
            .all(|((v1, c1), (v2, c2))| v1 == v2 && *c1 == -c2)
    }

    /// Evaluate `∑ c_k M(x_k)` under a concrete [`MbpModel`].
    fn eval_lhs(&self, model: &MbpModel) -> Option<BigRational> {
        let mut sum = br_zero();
        for (v, c) in &self.terms {
            let val = if self.is_int {
                BigRational::from_integer(model.ints.get(v)?.clone())
            } else {
                model.reals.get(v)?.clone()
            };
            sum += BigRational::from_integer(c.clone()) * val;
        }
        Some(sum)
    }
}

/// A blocking cube decomposed into normalized linear bounds and residual literals.
#[derive(Debug, Clone)]
pub(super) struct ParsedCube {
    pub(super) raw_lits: Vec<TermId>,
    /// `(source_raw_idx, form)` pairs; equalities contribute two entries
    /// sharing the same `source_raw_idx`.
    pub(super) lin: Vec<(usize, LinearForm)>,
    /// Sorted, deduplicated non-linear / Boolean residual literals.
    pub(super) residuals: Vec<TermId>,
}

/// Parse a blocking cube `raw_lits` into a [`ParsedCube`].
///
/// Returns `None` if `raw_lits` is empty, larger than 8 literals, or contains
/// no parseable linear arithmetic literal.
pub(super) fn parse_cube(raw_lits: &[TermId], tm: &TermManager) -> Option<ParsedCube> {
    if raw_lits.is_empty() || raw_lits.len() > 8 {
        return None;
    }
    let mut lin: Vec<(usize, LinearForm)> = Vec::new();
    let mut residuals: Vec<TermId> = Vec::new();

    for (idx, &lit) in raw_lits.iter().enumerate() {
        let forms = parse_linear_lit(lit, tm);
        if forms.is_empty() {
            residuals.push(lit);
        } else {
            for f in forms {
                lin.push((idx, f));
            }
        }
    }
    if lin.is_empty() {
        return None;
    }
    residuals.sort_unstable();
    residuals.dedup();
    Some(ParsedCube {
        raw_lits: raw_lits.to_vec(),
        lin,
        residuals,
    })
}

/// A candidate blocking cube synthesized by global guidance.
pub(super) struct Conjecture {
    pub(super) cube: Vec<TermId>,
    /// Single-bound widenings can easily hold at level 1 (`Init`) without being
    /// inductive at level `>= 2`; require them to pass consecution at `level`
    /// (pushable) so they never get stuck at level 1 and block fixpoint.
    pub(super) require_pushable: bool,
}

/// Synthesize candidate stronger blocking cubes from `new_cube` and `history`.
pub(super) fn synthesize_conjectures(
    new_cube: &ParsedCube,
    history: &[ParsedCube],
    init_models: &[MbpModel],
    tm: &mut TermManager,
) -> Vec<Conjecture> {
    let mut out: Vec<Conjecture> = Vec::new();

    for old in history.iter().rev() {
        if out.len() >= MAX_CONJECTURES_PER_LEMMA {
            break;
        }
        if old.residuals != new_cube.residuals {
            continue;
        }

        // Match each linear form of `new_cube` against a form in `old` with the
        // exact same direction vector.
        let mut matched_new_raw: Vec<bool> = vec![false; new_cube.raw_lits.len()];
        let mut unchanged_raw: Vec<bool> = vec![false; new_cube.raw_lits.len()];
        // `(new_raw_idx, new_form, old_form, delta)` for strictly shifted forms.
        let mut shifted: Vec<(usize, &LinearForm, &LinearForm, BigRational)> = Vec::new();

        for (src_idx, nf) in &new_cube.lin {
            if let Some((_, of)) = old.lin.iter().find(|(_, of)| nf.same_direction(of)) {
                matched_new_raw[*src_idx] = true;
                let delta = &nf.rhs - &of.rhs;
                if delta == br_zero() {
                    unchanged_raw[*src_idx] = true;
                } else {
                    shifted.push((*src_idx, nf, of, delta));
                }
            }
        }

        if shifted.is_empty() {
            continue;
        }

        // Require all linear raw literals of `new_cube` to have a matching
        // direction in `old`, and `old` to have the same number of raw literals
        // so we only extrapolate genuine shifted siblings.
        if old.raw_lits.len() != new_cube.raw_lits.len() {
            continue;
        }
        let all_lin_matched = new_cube.lin.iter().all(|(idx, _)| matched_new_raw[*idx]);
        if !all_lin_matched {
            continue;
        }

        // Count distinct shifted raw-literal indices.
        let mut shifted_raw_set: SmallVec<[usize; 4]> = SmallVec::new();
        for &(idx, _, _, _) in &shifted {
            if !shifted_raw_set.contains(&idx) {
                shifted_raw_set.push(idx);
            }
        }

        // ---- Case A: 2-literal opposite-shift ray convex hull ----
        if shifted_raw_set.len() == 2 {
            let mut emitted_pair = false;
            for &(idx_i, nf_i, _of_i, ref d_i) in &shifted {
                if emitted_pair || out.len() >= MAX_CONJECTURES_PER_LEMMA {
                    break;
                }
                if *d_i <= br_zero() {
                    continue;
                }
                for &(idx_j, nf_j, of_j, ref d_j) in &shifted {
                    if out.len() >= MAX_CONJECTURES_PER_LEMMA {
                        break;
                    }
                    if idx_i == idx_j || *d_j >= br_zero() || nf_i.is_int != nf_j.is_int {
                        continue;
                    }
                    if nf_i.is_opposite_direction(nf_j) {
                        continue;
                    }
                    let Some(comb) = combine_opposite_shifts(nf_i, d_i, nf_j, d_j) else {
                        continue;
                    };
                    let Some(comb_lit) = build_linear_lit(&comb, tm) else {
                        continue;
                    };

                    let mut base: Vec<TermId> = Vec::with_capacity(new_cube.raw_lits.len());
                    for (r_idx, &lit) in new_cube.raw_lits.iter().enumerate() {
                        if r_idx != idx_i && r_idx != idx_j {
                            base.push(lit);
                        }
                    }

                    // 1. Pure combined cube: `base ∧ comb`.
                    let mut pure_cand = base.clone();
                    pure_cand.push(comb_lit);
                    out.push(Conjecture {
                        cube: pure_cand,
                        require_pushable: false,
                    });

                    // 2. Ray-guarded cube: `base ∧ guard_j ∧ comb`, where
                    //    `guard_j` is `a_j · x <= max(b_j_old, b_j_new) = b_j_old`
                    //    (since `d_j < 0`, `b_j` shrinks as `t` grows, so
                    //    `b_j_old` holds for every `t >= 0`).
                    if out.len() < MAX_CONJECTURES_PER_LEMMA
                        && let Some(guard_lit) = build_linear_lit(of_j, tm)
                        && guard_lit != comb_lit
                    {
                        let mut guarded = base;
                        guarded.push(guard_lit);
                        guarded.push(comb_lit);
                        out.push(Conjecture {
                            cube: guarded,
                            require_pushable: false,
                        });
                    }
                    emitted_pair = true;
                    break;
                }
            }
            continue;
        }

        // ---- Case B: single-bound widening ----
        if shifted_raw_set.len() == 1 {
            let s_idx = shifted_raw_set[0];
            // Pick a growing bound (`delta > 0`) on `s_idx`.
            let Some(&(_, nf, _, ref _delta)) = shifted
                .iter()
                .find(|&&(i, _, _, ref d)| i == s_idx && *d > br_zero())
            else {
                continue;
            };
            let mut base: Vec<TermId> = Vec::with_capacity(new_cube.raw_lits.len());
            for (r_idx, &lit) in new_cube.raw_lits.iter().enumerate() {
                if r_idx != s_idx {
                    base.push(lit);
                }
            }

            // 1. Try dropping the shifting bound altogether.
            if !base.is_empty() && out.len() < MAX_CONJECTURES_PER_LEMMA {
                out.push(Conjecture {
                    cube: base.clone(),
                    require_pushable: true,
                });
            }

            // 2. Try jumping to the `Init`-model boundary (and midpoint) for Int.
            if nf.is_int && !init_models.is_empty() && out.len() < MAX_CONJECTURES_PER_LEMMA {
                let mut min_init: Option<BigRational> = None;
                for m in init_models {
                    if !base.iter().all(|&lit| m.eval_bool(lit, tm) == Some(true)) {
                        continue;
                    }
                    if let Some(val) = nf.eval_lhs(m) {
                        min_init = Some(match min_init {
                            Some(cur) => cur.min(val),
                            None => val,
                        });
                    }
                }
                if let Some(mi) = min_init
                    && mi > nf.rhs
                {
                    let target_rhs = &mi - br_one();
                    if target_rhs > nf.rhs {
                        let widened = LinearForm {
                            terms: nf.terms.clone(),
                            rhs: target_rhs.clone(),
                            strict: false,
                            is_int: true,
                        };
                        if let Some(wlit) = build_linear_lit(&widened, tm) {
                            let mut cand = base.clone();
                            cand.push(wlit);
                            out.push(Conjecture {
                                cube: cand,
                                require_pushable: true,
                            });
                        }
                        let gap = &target_rhs - &nf.rhs;
                        if gap >= BigRational::from_integer(BigInt::from(4))
                            && out.len() < MAX_CONJECTURES_PER_LEMMA
                        {
                            let mid_int = ((&nf.rhs + &target_rhs)
                                / BigRational::from_integer(BigInt::from(2)))
                            .floor();
                            let mid_form = LinearForm {
                                terms: nf.terms.clone(),
                                rhs: mid_int,
                                strict: false,
                                is_int: true,
                            };
                            if let Some(mlit) = build_linear_lit(&mid_form, tm) {
                                let mut cand = base;
                                cand.push(mlit);
                                out.push(Conjecture {
                                    cube: cand,
                                    require_pushable: true,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    out
}

/// Check whether `strong` syntactically or linear-bound subsumes `weak`
/// (meaning `weak ⇒ strong` as bad cubes, so `¬strong ⇒ ¬weak` as lemmas).
pub(super) fn cube_subsumes(strong: &[TermId], weak: &[TermId], tm: &TermManager) -> bool {
    if strong.is_empty() || strong.len() > weak.len() {
        return false;
    }
    // 1. Exact syntactic subset: every literal of `strong` is in `weak`.
    if strong.iter().all(|s| weak.contains(s)) {
        return true;
    }
    // 2. Single-literal linear-bound dominance: `a·x <= b_strong` subsumes
    //    `a·x <= b_weak` whenever `b_strong >= b_weak` (stronger bad cube =
    //    larger excluded region).
    if strong.len() == 1 && weak.len() == 1 {
        let s_forms = parse_linear_lit(strong[0], tm);
        let w_forms = parse_linear_lit(weak[0], tm);
        if s_forms.len() == 1 && w_forms.len() == 1 {
            let sf = &s_forms[0];
            let wf = &w_forms[0];
            if sf.is_int == wf.is_int && sf.terms == wf.terms {
                if sf.rhs > wf.rhs {
                    return true;
                }
                if sf.rhs == wf.rhs && (!sf.strict || wf.strict) {
                    return true;
                }
            }
        }
    }
    false
}

/// Form the minimal positive integer combination `m_i * f_i + m_j * f_j`
/// satisfying `m_i * d_i + m_j * d_j == 0` (`d_i > 0`, `d_j < 0`).
fn combine_opposite_shifts(
    f_i: &LinearForm,
    d_i: &BigRational,
    f_j: &LinearForm,
    d_j: &BigRational,
) -> Option<LinearForm> {
    let abs_dj = -d_j;
    // Want m_i / m_j = abs_dj / d_i.
    let ratio = &abs_dj / d_i;
    let m_i = bi_to_i64(ratio.numer())?;
    let m_j = bi_to_i64(ratio.denom())?;
    if m_i <= 0 || m_j <= 0 || m_i > MAX_MULTIPLIER || m_j > MAX_MULTIPLIER {
        return None;
    }

    let mut acc: FxHashMap<TermId, BigInt> = FxHashMap::default();
    let bi = BigInt::from(m_i);
    let bj = BigInt::from(m_j);
    for (v, c) in &f_i.terms {
        *acc.entry(*v).or_insert_with(bi_zero) += &bi * c;
    }
    for (v, c) in &f_j.terms {
        *acc.entry(*v).or_insert_with(bi_zero) += &bj * c;
    }
    let zero_bi = bi_zero();
    let mut terms: Vec<(TermId, BigInt)> = acc.into_iter().filter(|(_, c)| *c != zero_bi).collect();
    if terms.is_empty() || terms.len() > MAX_COMB_VARS {
        return None;
    }
    terms.sort_by_key(|(v, _)| v.raw());

    let mut rhs =
        BigRational::from_integer(bi) * &f_i.rhs + BigRational::from_integer(bj) * &f_j.rhs;
    let strict = f_i.strict || f_j.strict;

    // Normalize by GCD of coefficients.
    let mut g = bi_zero();
    for (_, c) in &terms {
        g = bi_gcd(&g, c);
    }
    if g > bi_one() {
        for (_, c) in &mut terms {
            *c /= &g;
        }
        rhs /= BigRational::from_integer(g);
    }
    if f_i.is_int {
        rhs = rhs.floor();
    }
    for (_, c) in &terms {
        if bi_to_i64(&bi_abs(c)).is_none_or(|x| x > MAX_COEFF_ABS) {
            return None;
        }
    }
    if bi_to_i64(&bi_abs(rhs.numer())).is_none_or(|x| x > MAX_COEFF_ABS)
        || bi_to_i64(&bi_abs(rhs.denom())).is_none_or(|x| x > MAX_COEFF_ABS)
    {
        return None;
    }

    Some(LinearForm {
        terms,
        rhs,
        strict: if f_i.is_int { false } else { strict },
        is_int: f_i.is_int,
    })
}

/// Parse a literal into 0, 1, or 2 normalized [`LinearForm`]s.
fn parse_linear_lit(lit: TermId, tm: &TermManager) -> SmallVec<[LinearForm; 2]> {
    let mut out = SmallVec::new();
    let mut cur = lit;
    let mut neg = false;
    while let Some(TermKind::Not(inner)) = tm.get(cur).map(|t| &t.kind) {
        cur = *inner;
        neg = !neg;
    }
    let Some(node) = tm.get(cur) else {
        return out;
    };
    let int_sort = tm.sorts.int_sort;
    let real_sort = tm.sorts.real_sort;

    let (lhs, rhs, op) = match &node.kind {
        TermKind::Le(a, b) => (*a, *b, if neg { CmpOp::Gt } else { CmpOp::Le }),
        TermKind::Lt(a, b) => (*a, *b, if neg { CmpOp::Ge } else { CmpOp::Lt }),
        TermKind::Ge(a, b) => (*a, *b, if neg { CmpOp::Lt } else { CmpOp::Ge }),
        TermKind::Gt(a, b) => (*a, *b, if neg { CmpOp::Le } else { CmpOp::Gt }),
        TermKind::Eq(a, b) if !neg => (*a, *b, CmpOp::Eq),
        _ => return out,
    };

    let Some(sort) = tm.get(lhs).map(|t| t.sort) else {
        return out;
    };
    let is_int = if sort == int_sort {
        true
    } else if sort == real_sort {
        false
    } else {
        return out;
    };

    // Extract linear form `acc · x + c = lhs - rhs`.
    let mut acc: FxHashMap<TermId, BigRational> = FxHashMap::default();
    let mut c = br_zero();
    if !extract_linear_expr(lhs, &br_one(), tm, &mut acc, &mut c) {
        return out;
    }
    if !extract_linear_expr(rhs, &(-br_one()), tm, &mut acc, &mut c) {
        return out;
    }

    match op {
        CmpOp::Le => {
            if let Some(f) = normalize_ineq(&acc, &-c, false, is_int) {
                out.push(f);
            }
        }
        CmpOp::Lt => {
            if let Some(f) = normalize_ineq(&acc, &-c, true, is_int) {
                out.push(f);
            }
        }
        CmpOp::Ge => {
            let neg_acc: FxHashMap<TermId, BigRational> =
                acc.into_iter().map(|(v, k)| (v, -k)).collect();
            if let Some(f) = normalize_ineq(&neg_acc, &c, false, is_int) {
                out.push(f);
            }
        }
        CmpOp::Gt => {
            let neg_acc: FxHashMap<TermId, BigRational> =
                acc.into_iter().map(|(v, k)| (v, -k)).collect();
            if let Some(f) = normalize_ineq(&neg_acc, &c, true, is_int) {
                out.push(f);
            }
        }
        CmpOp::Eq => {
            if let Some(f1) = normalize_ineq(&acc, &(-c.clone()), false, is_int) {
                out.push(f1);
            }
            let neg_acc: FxHashMap<TermId, BigRational> =
                acc.into_iter().map(|(v, k)| (v, -k)).collect();
            if let Some(f2) = normalize_ineq(&neg_acc, &c, false, is_int) {
                out.push(f2);
            }
        }
    }

    out
}

#[derive(Clone, Copy)]
enum CmpOp {
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
}

fn extract_linear_expr(
    term: TermId,
    scale: &BigRational,
    tm: &TermManager,
    acc: &mut FxHashMap<TermId, BigRational>,
    c: &mut BigRational,
) -> bool {
    nixie_core::stack_guard!(false);
    let Some(node) = tm.get(term) else {
        return false;
    };
    match &node.kind {
        TermKind::IntConst(n) => {
            *c += scale * BigRational::from_integer(n.clone());
            true
        }
        TermKind::RealConst(r) => {
            let br = BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()));
            *c += scale * br;
            true
        }
        TermKind::Var(_) => {
            *acc.entry(term).or_insert_with(br_zero) += scale.clone();
            true
        }
        TermKind::Neg(a) => extract_linear_expr(*a, &(-scale.clone()), tm, acc, c),
        TermKind::Add(args) => {
            for &a in args {
                if !extract_linear_expr(a, scale, tm, acc, c) {
                    return false;
                }
            }
            true
        }
        TermKind::Sub(a, b) => {
            extract_linear_expr(*a, scale, tm, acc, c)
                && extract_linear_expr(*b, &(-scale.clone()), tm, acc, c)
        }
        TermKind::Mul(args) => {
            let mut const_prod = br_one();
            let mut non_const: Option<TermId> = None;
            for &a in args {
                match tm.get(a).map(|t| &t.kind) {
                    Some(TermKind::IntConst(n)) => {
                        const_prod *= BigRational::from_integer(n.clone());
                    }
                    Some(TermKind::RealConst(r)) => {
                        const_prod *=
                            BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()));
                    }
                    _ => {
                        if non_const.is_some() {
                            return false;
                        }
                        non_const = Some(a);
                    }
                }
            }
            let next_scale = scale * const_prod;
            match non_const {
                Some(inner) => extract_linear_expr(inner, &next_scale, tm, acc, c),
                None => {
                    *c += next_scale;
                    true
                }
            }
        }
        _ => false,
    }
}

/// Normalize `acc · x <= rhs` (or `< rhs` if `strict`) to primitive integer
/// coefficients.
fn normalize_ineq(
    acc: &FxHashMap<TermId, BigRational>,
    rhs: &BigRational,
    strict: bool,
    is_int: bool,
) -> Option<LinearForm> {
    let zero_br = br_zero();
    let non_zero: Vec<(TermId, &BigRational)> = acc
        .iter()
        .filter(|(_, k)| **k != zero_br)
        .map(|(&v, k)| (v, k))
        .collect();
    if non_zero.is_empty() || non_zero.len() > MAX_COMB_VARS {
        return None;
    }

    // Clear denominators across all variable coefficients.
    let mut denom_lcm = bi_one();
    for &(_, k) in &non_zero {
        denom_lcm = bi_lcm(&denom_lcm, k.denom());
        if denom_lcm.bits() > 48 {
            return None;
        }
    }

    let mut terms: Vec<(TermId, BigInt)> = Vec::with_capacity(non_zero.len());
    let mut g = bi_zero();
    for &(v, k) in &non_zero {
        let scaled = k * BigRational::from_integer(denom_lcm.clone());
        debug_assert!(scaled.is_integer());
        let n = scaled.numer().clone();
        g = bi_gcd(&g, &n);
        terms.push((v, n));
    }
    if g == bi_zero() {
        return None;
    }
    terms.sort_by_key(|(v, _)| v.raw());

    let mut scaled_rhs = rhs * BigRational::from_integer(denom_lcm);
    if is_int && strict {
        // `lhs < rhs` over integers: `lhs <= ceil(rhs) - 1`.
        let ceil = scaled_rhs.ceil();
        scaled_rhs = ceil - br_one();
    }
    if g > bi_one() {
        for (_, c) in &mut terms {
            *c /= &g;
        }
        scaled_rhs /= BigRational::from_integer(g);
    }
    if is_int {
        scaled_rhs = scaled_rhs.floor();
    }

    for (_, c) in &terms {
        if bi_to_i64(&bi_abs(c)).is_none_or(|x| x > MAX_COEFF_ABS) {
            return None;
        }
    }

    Some(LinearForm {
        terms,
        rhs: scaled_rhs,
        strict: if is_int { false } else { strict },
        is_int,
    })
}

/// Materialize a normalized [`LinearForm`] back into a canonical [`TermId`].
fn build_linear_lit(form: &LinearForm, tm: &mut TermManager) -> Option<TermId> {
    let mut pos_terms: Vec<TermId> = Vec::new();
    let mut neg_terms: Vec<TermId> = Vec::new();

    let one_bi = bi_one();
    let zero_bi = bi_zero();
    for &(v, ref c) in &form.terms {
        let abs_c = bi_abs(c);
        let term = if abs_c == one_bi {
            v
        } else if form.is_int {
            let coeff = tm.mk_int(abs_c);
            tm.mk_mul([coeff, v])
        } else {
            let n = bi_to_i64(&abs_c)?;
            let coeff = tm.mk_real(Rational64::from_integer(n));
            tm.mk_mul([coeff, v])
        };
        if *c > zero_bi {
            pos_terms.push(term);
        } else {
            neg_terms.push(term);
        }
    }

    // Place constant on the side where it is non-negative when possible:
    // `pos - neg <= rhs`  <=>  `pos <= neg + rhs` (if rhs >= 0)
    //                     <=>  `pos + (-rhs) <= neg` (if rhs < 0).
    let const_term = |val: &BigRational, tm: &mut TermManager| -> Option<TermId> {
        if *val == br_zero() {
            return None;
        }
        if form.is_int {
            Some(tm.mk_int(val.numer().clone()))
        } else {
            let n = bi_to_i64(val.numer())?;
            let d = bi_to_i64(val.denom())?;
            Some(tm.mk_real(Rational64::new(n, d)))
        }
    };

    if form.rhs > br_zero() {
        if let Some(ct) = const_term(&form.rhs, tm) {
            neg_terms.push(ct);
        }
    } else if form.rhs < br_zero() {
        let neg_rhs = -&form.rhs;
        if let Some(ct) = const_term(&neg_rhs, tm) {
            pos_terms.push(ct);
        }
    }

    let zero = if form.is_int {
        tm.mk_int(0)
    } else {
        tm.mk_real(Rational64::from_integer(0))
    };
    let lhs = match pos_terms.len() {
        0 => zero,
        1 => pos_terms[0],
        _ => tm.mk_add(pos_terms),
    };
    let rhs = match neg_terms.len() {
        0 => zero,
        1 => neg_terms[0],
        _ => tm.mk_add(neg_terms),
    };

    Some(if form.strict {
        tm.mk_lt(lhs, rhs)
    } else {
        tm.mk_le(lhs, rhs)
    })
}
