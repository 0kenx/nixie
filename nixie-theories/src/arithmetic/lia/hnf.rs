//! Hermite Normal Form and complete integer-equality solving.
//!
//! # What this module computes
//!
//! [`HermiteNormalForm::try_compute`] reduces an integer matrix `A` by
//! **column operations only**, returning `H` and a unimodular `U` with
//!
//! ```text
//! A · U = H
//! ```
//!
//! where `H` is in column-echelon (Hermite) form:
//!
//! * the pivot columns are exactly the first `r` columns (`r` = rank),
//!   each pivot row carrying zeros to the right of its pivot;
//! * pivot entries are strictly positive;
//! * among pivot rows the form is lower-triangular, and the canonical
//!   reduction pass leaves every below-diagonal entry `H[i][j]` (of pivot
//!   row `i`, column `j < i`) reduced modulo the row's own pivot
//!   (`0 ≤ H[i][j] < H[i][i]`);
//! * `U` is unimodular (`|det U| = 1`), so `x ↦ U·x` is a bijection of
//!   `ℤⁿ` and the columns of `H` generate exactly the lattice generated
//!   by the columns of `A`.
//!
//! `pivot_rows` lists the row of each pivot in order. For full-row-rank
//! inputs this is the textbook HNF (`[L | 0]` with `L` lower triangular,
//! zero rows at the bottom); for rank-deficient inputs, zero rows may be
//! interleaved – pure column operations cannot reorder rows – and
//! `pivot_rows` is the authoritative echelon ordering.
//!
//! # Why this file was rewritten
//!
//! The previous implementation was not a Hermite Normal Form: its pivot
//! search mis-indexed (`col + idx` over an already-absolute `idx`) and
//! could panic out of bounds on common inputs; its sign normalization
//! negated a *row* of `H` while updating a *column* of `U`, permanently
//! breaking the documented `A·U = H` invariant (measured: for
//! `A = [[-2, 5], [0, 3]]` it returned `H = [[2, 1], [0, 3]]`,
//! `U = [[-1, 0], [-3, 1]]` with `A·U = [[-13, 5], [-9, 3]]`); it never
//! eliminated entries below pivots; and all arithmetic was unchecked
//! `i64`. It had no callers and no tests. See
//! `agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`.
//!
//! # Arithmetic contract
//!
//! All elimination runs in `i128` with a magnitude guard
//! ([`MAG_BOUND`]): every stored intermediate must satisfy `|v| ≤
//! MAG_BOUND`, under which the products and sums of the update rules
//! cannot overflow `i128`. Any violation – or a system larger than the
//! entry budget – makes the API return `None` / [`EqSolution::GiveUp`]:
//! callers fall back to their search path. A wrapped answer is never
//! returned (the same honest-skip policy as the rest of the arithmetic
//! stack).

use crate::prelude::*;
/// Magnitude bound for every stored intermediate during elimination.
/// Update rules multiply at most two stored values (plus a gcd cofactor
/// of similar size), so `|v| ≤ 2^40` keeps every product below `2^82`,
/// far inside `i128`.
///
/// This is the bound [`HermiteNormalForm::try_compute`] runs under: its
/// outputs are `i64` matrices, so its intermediates must stay in a range
/// whose products and Bézout cofactors narrow back to `i64` (it has no
/// production callers today; the contract is kept for its API role).
#[cfg(test)]
const MAG_BOUND: i128 = 1 << 40;

/// The bound [`solve_integer_eq_system`] runs under.  Its inputs are
/// `i64`-range coefficients and constants (the `IntEquation` rows the
/// Diophantine check feeds it), so `2^63 − 1` admits EVERY legal input
/// while keeping every stored entry within the range whose pairwise
/// products still fit `i128` (`2^63 · 2^63 = 2^126 < 2^127`) – and the
/// update arithmetic below is CHECKED, so a growth spurt outside the
/// bound trips to `GiveUp` instead of wrapping.  The historical blanket
/// `2^40` refused every wide-constant system at the first substitution
/// (`2y + 4q = 2^62 − 3` – the mod-axiom parity refutation – was a
/// `GiveUp`, degrading a decidable `unsat` to `unknown`).
const MAG_BOUND_SOLVE: i128 = (1i128 << 63) - 1;

/// Entry budget for the reduced matrix `H`: systems with `rows × cols`
/// larger than this defer to the caller's search.
const MAX_ENTRIES: usize = 200_000;

/// Entry budget for the explicit `cols × cols` unimodular transform `U`
/// requested by [`HermiteNormalForm::try_compute`], guarded separately
/// from `rows × cols` with checked multiplication so wide, shallow
/// matrices never allocate a quadratic transform.
#[cfg(test)]
const MAX_TRANSFORM_ENTRIES: usize = 200_000;

/// Maximum number of logged elementary column operations retained by
/// [`solve_integer_eq_system`].  Since each `Combine` zeroes one open
/// entry of `H` and each pivot adds at most one `Swap` and one `Negate`,
/// any matrix within `MAX_ENTRIES` stays well inside this bound; the
/// explicit check keeps workspace strictly bounded.
const MAX_COL_OPS: usize = MAX_ENTRIES + 1_024;

/// Result of [`solve_integer_eq_system`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EqSolution {
    /// The system `A·x = b` has no integer solution, with the indices of
    /// the input rows responsible (the lineage of the reduced row whose
    /// exact-divisibility failed, or the failing consistency row).  This
    /// is the small infeasibility core CDCL(T) needs: a full-core clause
    /// teaches the SAT solver nothing it can resolve usefully.
    Infeasible(Vec<usize>),
    /// An integer solution (free variables set to zero). The witness is
    /// indexed by the matrix's column order.
    Feasible(Vec<i128>),
    /// A guard tripped (magnitude or size): no verdict, defer.
    GiveUp,
}

/// Hermite (column-echelon) normal form with its unimodular transform.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct HermiteNormalForm {
    /// `H` with `A · U = H`.
    pub matrix: Vec<Vec<i64>>,
    /// Unimodular `U` with `A · U = H`.
    pub transform: Vec<Vec<i64>>,
    /// Row of the pivot in each pivot column `0..rank`, in order.
    pub pivot_rows: Vec<usize>,
}

/// Iterative extended GCD over `i128`: returns `(g, s, t)` with
/// `g = gcd(|a|, |b|) ≥ 0`, `s·a + t·b = g`, and `|s| ≤ |b|/(2g)`,
/// `|t| ≤ |a|/(2g)` for nonzero `g` (the classic Bézout bounds).
fn ext_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1i128, 0i128);
    let (mut old_t, mut t) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let nr = old_r - q * r;
        old_r = r;
        r = nr;
        let ns = old_s - q * s;
        old_s = s;
        s = ns;
        let nt = old_t - q * t;
        old_t = t;
        t = nt;
    }
    // Normalize the gcd to be non-negative (flipping the sign of a
    // Bézout pair together with it keeps `s·a + t·b = g`).
    if old_r < 0 {
        (-old_r, -old_s, -old_t)
    } else {
        (old_r, old_s, old_t)
    }
}

/// Checked magnitude guard: `Some(v)` when `v` is within `mag`, `None`
/// when the guard trips (the caller declines – never wraps).
fn fits(v: i128, mag: i128) -> Option<i128> {
    if (-mag..=mag).contains(&v) {
        Some(v)
    } else {
        None
    }
}

/// Elementary column operation applied to `H` on the right (`H' = H · E`).
///
/// Replaying `ops` in reverse chronological order on `v = [z; 0]` computes
/// `x = E_1 · E_2 · … · E_k · v = U · v` in `O(|ops|)` time and space
/// without materializing the `cols × cols` matrix `U`.
#[derive(Debug, Clone, Copy)]
enum ColOp {
    /// 2×2 unimodular update:
    /// `col_p' = m11·col_p + m12·col_q`, `col_q' = m21·col_p + m22·col_q`.
    /// Left-multiplying a column vector `v` by the corresponding matrix `E`
    /// gives `v_p' = m11·v_p + m21·v_q`, `v_q' = m12·v_p + m22·v_q`.
    Combine {
        p: usize,
        q: usize,
        m11: i128,
        m12: i128,
        m21: i128,
        m22: i128,
    },
    /// Swap columns `p` and `q` (symmetric: swaps `v[p]` and `v[q]`).
    Swap { p: usize, q: usize },
    /// Negate column `col` (diagonal: negates `v[col]`).
    Negate { col: usize },
}

/// Sink for elementary column operations emitted by [`reduce_column_echelon`].
trait ColTransform {
    fn on_combine(
        &mut self,
        p: usize,
        q: usize,
        m11: i128,
        m12: i128,
        m21: i128,
        m22: i128,
        mag: i128,
    ) -> Option<()>;
    fn on_swap(&mut self, p: usize, q: usize) -> Option<()>;
    fn on_negate(&mut self, col: usize) -> Option<()>;
}

/// Operation-log transform used by [`solve_integer_eq_system`]: records
/// each elementary column step in chronological order in `O(1)` time and
/// space per step.
struct OpLog {
    ops: Vec<ColOp>,
}

impl OpLog {
    fn new() -> Self {
        Self { ops: Vec::new() }
    }

    fn push(&mut self, op: ColOp) -> Option<()> {
        if self.ops.len() >= MAX_COL_OPS {
            return None;
        }
        self.ops.push(op);
        Some(())
    }

    /// Apply the logged elementary matrices to `v` in reverse chronological
    /// order, computing `U · v` with checked `i128` arithmetic.
    fn replay_reverse(&self, v: &mut [i128]) -> Option<()> {
        for &op in self.ops.iter().rev() {
            match op {
                ColOp::Combine {
                    p,
                    q,
                    m11,
                    m12,
                    m21,
                    m22,
                } => {
                    let (vp, vq) = (v[p], v[q]);
                    if vp == 0 && vq == 0 {
                        continue;
                    }
                    let np = m11.checked_mul(vp)?.checked_add(m21.checked_mul(vq)?)?;
                    let nq = m12.checked_mul(vp)?.checked_add(m22.checked_mul(vq)?)?;
                    v[p] = np;
                    v[q] = nq;
                }
                ColOp::Swap { p, q } => {
                    v.swap(p, q);
                }
                ColOp::Negate { col } => {
                    v[col] = v[col].checked_neg()?;
                }
            }
        }
        Some(())
    }
}

impl ColTransform for OpLog {
    fn on_combine(
        &mut self,
        p: usize,
        q: usize,
        m11: i128,
        m12: i128,
        m21: i128,
        m22: i128,
        _mag: i128,
    ) -> Option<()> {
        self.push(ColOp::Combine {
            p,
            q,
            m11,
            m12,
            m21,
            m22,
        })
    }

    fn on_swap(&mut self, p: usize, q: usize) -> Option<()> {
        self.push(ColOp::Swap { p, q })
    }

    fn on_negate(&mut self, col: usize) -> Option<()> {
        self.push(ColOp::Negate { col })
    }
}

/// Dense `cols × cols` unimodular transform used when a caller explicitly
/// asks for the full matrix `U` ([`HermiteNormalForm::try_compute`] and
/// differential tests).
#[cfg(test)]
struct DenseTransform {
    u: Vec<Vec<i128>>,
}

#[cfg(test)]
impl DenseTransform {
    /// Allocate the `cols × cols` identity transform, guarding `cols²`
    /// separately with checked multiplication.
    fn identity(cols: usize) -> Option<Self> {
        let transform_entries = cols.checked_mul(cols)?;
        if transform_entries > MAX_TRANSFORM_ENTRIES {
            return None;
        }
        let mut u: Vec<Vec<i128>> = vec![vec![0i128; cols]; cols];
        for (i, row) in u.iter_mut().enumerate() {
            row[i] = 1;
        }
        Some(Self { u })
    }
}

#[cfg(test)]
impl ColTransform for DenseTransform {
    fn on_combine(
        &mut self,
        p: usize,
        q: usize,
        m11: i128,
        m12: i128,
        m21: i128,
        m22: i128,
        mag: i128,
    ) -> Option<()> {
        for row in self.u.iter_mut() {
            let (up, uq) = (row[p], row[q]);
            if up == 0 && uq == 0 {
                continue;
            }
            let np = m11.checked_mul(up)?.checked_add(m12.checked_mul(uq)?)?;
            let nq = m21.checked_mul(up)?.checked_add(m22.checked_mul(uq)?)?;
            fits(np, mag)?;
            fits(nq, mag)?;
            row[p] = np;
            row[q] = nq;
        }
        Some(())
    }

    fn on_swap(&mut self, p: usize, q: usize) -> Option<()> {
        for row in self.u.iter_mut() {
            row.swap(p, q);
        }
        Some(())
    }

    fn on_negate(&mut self, col: usize) -> Option<()> {
        for row in self.u.iter_mut() {
            row[col] = row[col].checked_neg()?;
        }
        Some(())
    }
}

/// Column-echelon reduction state with explicit dense transform `U`
/// (used by HNF computation and differential tests against the op-log path).
#[cfg(test)]
struct ColEchelon {
    h: Vec<Vec<i128>>,
    u: Vec<Vec<i128>>,
    pivot_rows: Vec<usize>,
    rank: usize,
}

/// Column-echelon reduction state with logged elementary column operations
/// (used by [`solve_integer_eq_system`]).
struct ColEchelonLogged {
    h: Vec<Vec<i128>>,
    ops: OpLog,
    pivot_rows: Vec<usize>,
    rank: usize,
    cols: usize,
}

/// Reduce `a` (rows × cols, row-major) to column-echelon form, forwarding
/// every elementary column operation to `transform`.
///
/// Invariant maintained: `orig_a · U_current = H_current`, and before
/// processing row `r`, every row `r' < r` has zeros across all open
/// columns `cs..cols`.
///
/// After the call: pivot columns are `0..rank`; pivot row `pivot_rows[i]`
/// has zeros right of column `i` and a positive pivot at column `i`.
/// Returns `None` when a magnitude/size guard trips or `a` is ragged.
/// All update arithmetic is CHECKED: a Euclid step on entries within `mag`
/// computes products of at most `mag²` (fits `i128` for `mag ≤ 2^63`) and
/// sums of at most two such products, so a trip is always a guard decision,
/// never a wrapped intermediate.
fn reduce_column_echelon<T: ColTransform>(
    a: &[Vec<i128>],
    mag: i128,
    transform: &mut T,
) -> Option<(Vec<Vec<i128>>, Vec<usize>)> {
    let rows = a.len();
    let cols = a.first().map_or(0, Vec::len);
    if a.iter().any(|row| row.len() != cols) {
        return None;
    }
    if rows.checked_mul(cols)? > MAX_ENTRIES {
        return None;
    }
    let mut h: Vec<Vec<i128>> = a.to_vec();
    let mut pivot_rows: Vec<usize> = Vec::new();

    for r in 0..rows {
        let cs = pivot_rows.len(); // pivot columns found so far
        // Find the leftmost nonzero in row r over the open columns cs..cols.
        let Some(p) = (cs..cols).find(|&c| h[r][c] != 0) else {
            continue;
        };
        // Single linear pass over (p+1)..cols: each Euclid step reduces
        // (h[r][p], h[r][q]) to (g > 0, 0), so `p` remains the unique
        // nonzero in cs..=q without rescanning from `cs`.
        for q in (p + 1)..cols {
            let b0 = h[r][q];
            if b0 == 0 {
                continue;
            }
            let a0 = h[r][p];
            // Guard `i128::MIN` before `ext_gcd` / negation.
            let neg_b0 = b0.checked_neg()?;
            a0.checked_neg()?;
            let (g, s, t) = ext_gcd(a0, b0);
            if g == 0 {
                break;
            }
            // Unimodular pair update (det = s·(a0/g) − t·(−b0/g) = 1):
            //   c_p' =  s·c_p + t·c_q
            //   c_q' = -(b0/g)·c_p + (a0/g)·c_q     (zeroes h[r][q])
            let (m11, m12) = (s, t);
            let (m21, m22) = (neg_b0 / g, a0 / g);
            // Rows 0..r already have zeros across cs..cols by the echelon
            // invariant, so column operations on (p, q) leave them zero.
            // Row r itself becomes (g, 0).
            fits(g, mag)?;
            h[r][p] = g;
            h[r][q] = 0;
            for row in &mut h[(r + 1)..] {
                let (hp, hq) = (row[p], row[q]);
                if hp == 0 && hq == 0 {
                    continue;
                }
                let np = m11.checked_mul(hp)?.checked_add(m12.checked_mul(hq)?)?;
                let nq = m21.checked_mul(hp)?.checked_add(m22.checked_mul(hq)?)?;
                fits(np, mag)?;
                fits(nq, mag)?;
                row[p] = np;
                row[q] = nq;
            }
            transform.on_combine(p, q, m11, m12, m21, m22, mag)?;
        }
        // Install `p` (the sole remaining nonzero in row r across cs..cols)
        // as the pivot at column `cs`.
        if p != cs {
            for row in &mut h[r..] {
                row.swap(p, cs);
            }
            transform.on_swap(p, cs)?;
        }
        if h[r][cs] < 0 {
            for row in &mut h[r..] {
                row[cs] = row[cs].checked_neg()?;
            }
            transform.on_negate(cs)?;
        }
        pivot_rows.push(r);
    }
    Some((h, pivot_rows))
}

/// Column-echelon reduction with full dense transform `U` (guarded on both
/// `rows × cols` and `cols²`).
#[cfg(test)]
fn column_echelon(a: &[Vec<i128>], mag: i128) -> Option<ColEchelon> {
    let cols = a.first().map_or(0, Vec::len);
    let mut dense = DenseTransform::identity(cols)?;
    let (h, pivot_rows) = reduce_column_echelon(a, mag, &mut dense)?;
    Some(ColEchelon {
        rank: pivot_rows.len(),
        h,
        u: dense.u,
        pivot_rows,
    })
}

/// Column-echelon reduction with logged elementary column operations
/// (no `cols × cols` allocation).
fn column_echelon_logged(a: &[Vec<i128>], mag: i128) -> Option<ColEchelonLogged> {
    let cols = a.first().map_or(0, Vec::len);
    let mut ops = OpLog::new();
    let (h, pivot_rows) = reduce_column_echelon(a, mag, &mut ops)?;
    Some(ColEchelonLogged {
        rank: pivot_rows.len(),
        h,
        ops,
        pivot_rows,
        cols,
    })
}

/// Forward substitution and consistency check over a reduced column-echelon
/// matrix `h`, returning either the pivot assignment `z` (`Ok(z)`) or an
/// early [`EqSolution::Infeasible`] / [`EqSolution::GiveUp`].
///
/// Infeasibility depends only on `h`, `b`, and the original row lineage
/// (`pivot_rows`) – it never inspects the unimodular transform.
fn forward_substitute_echelon(
    h: &[Vec<i128>],
    pivot_rows: &[usize],
    b: &[i128],
) -> core::result::Result<Vec<i128>, EqSolution> {
    let mut z = vec![0i128; pivot_rows.len()];
    for (i, &pr) in pivot_rows.iter().enumerate() {
        // `b[pr]` is an `i64`-range input (`IntEquation::rhs`); the
        // accumulator below is CHECKED-only (exact within `i128`) – the
        // historical `fits` here is what refused every wide-constant
        // system before the first pivot.
        let mut val = b[pr];
        for (j, &zj) in z[..i].iter().enumerate() {
            let term = h[pr][j].checked_mul(zj).ok_or(EqSolution::GiveUp)?;
            val = val.checked_sub(term).ok_or(EqSolution::GiveUp)?;
        }
        let d = h[pr][i];
        if d == 0 {
            return Err(EqSolution::GiveUp);
        }
        if val % d != 0 {
            // Lineage: the failing effective row is `pr` after
            // substituting the earlier pivots, so every pivot row that
            // fed a z value (transitively) is responsible.
            let mut core: Vec<usize> = pivot_rows[..=i].to_vec();
            core.sort_unstable();
            core.dedup();
            return Err(EqSolution::Infeasible(core));
        }
        z[i] = val / d;
    }
    // Consistency rows: non-pivot rows must be satisfied (their entries
    // live only in pivot columns by the echelon invariant). `pivot_rows` is
    // strictly increasing, so a cursor skips pivot rows in O(1).
    let mut pivot_cursor = 0usize;
    for (w, row) in h.iter().enumerate() {
        if pivot_rows.get(pivot_cursor) == Some(&w) {
            pivot_cursor += 1;
            continue;
        }
        let mut sum: i128 = 0;
        for (j, &zj) in z.iter().enumerate() {
            let term = row[j].checked_mul(zj).ok_or(EqSolution::GiveUp)?;
            sum = sum.checked_add(term).ok_or(EqSolution::GiveUp)?;
        }
        if sum != b[w] {
            // The consistency row failed on its own; the earlier pivots
            // determined z, so their lineage is responsible too.
            let mut core: Vec<usize> = vec![w];
            core.extend_from_slice(pivot_rows);
            core.sort_unstable();
            core.dedup();
            return Err(EqSolution::Infeasible(core));
        }
    }
    Ok(z)
}

/// Decide the integer system `A·x = b` completely.
///
/// Soundness and completeness both hold for the returned verdicts:
/// `Infeasible` is a proof (forward substitution found an indivisible
/// pivot row, or a consistency row fails); `Feasible` is a witness (with
/// free variables set to zero, which is lossless: in column-echelon form
/// the pivot variables are *uniquely determined* by the earlier ones, so
/// either every choice of free variables works or none does – unlike
/// row-Gaussian elimination with free variables, where integrality can
/// depend on the free choice, this substitution order never consults
/// them).
///
/// Reduces `H` while logging elementary column operations (`O(rows·cols)`
/// workspace) and recovers witnesses `x = U·[z; 0]` by replaying the
/// logged operations in reverse chronological order, avoiding the
/// `cols × cols` transform matrix.
pub(crate) fn solve_integer_eq_system(a: &[Vec<i128>], b: &[i128]) -> EqSolution {
    if a.len() != b.len() {
        return EqSolution::GiveUp;
    }
    let Some(e) = column_echelon_logged(a, MAG_BOUND_SOLVE) else {
        return EqSolution::GiveUp;
    };
    let z = match forward_substitute_echelon(&e.h, &e.pivot_rows, b) {
        Ok(z) => z,
        Err(early) => return early,
    };
    // Witness: y = [z; 0] over the transformed columns, x = U·y via
    // reverse replay of the logged elementary column matrices.
    let mut x = vec![0i128; e.cols];
    x[..e.rank].copy_from_slice(&z);
    if e.ops.replay_reverse(&mut x).is_none() {
        return EqSolution::GiveUp;
    }
    EqSolution::Feasible(x)
}

/// Dense-transform reference path for [`solve_integer_eq_system`]:
/// materializes the full `cols × cols` unimodular matrix `U` (subject to
/// `MAX_TRANSFORM_ENTRIES`) and multiplies `U · [z; 0]`.  Used by tests to
/// cross-check the operation-replay solver on small systems.
#[cfg(test)]
fn solve_integer_eq_system_dense(a: &[Vec<i128>], b: &[i128]) -> EqSolution {
    if a.len() != b.len() {
        return EqSolution::GiveUp;
    }
    let Some(e) = column_echelon(a, MAG_BOUND_SOLVE) else {
        return EqSolution::GiveUp;
    };
    let z = match forward_substitute_echelon(&e.h, &e.pivot_rows, b) {
        Ok(z) => z,
        Err(early) => return early,
    };
    let cols = e.u.len();
    let mut x = vec![0i128; cols];
    for (c, xc) in x.iter_mut().enumerate() {
        let mut acc: i128 = 0;
        for (j, &zj) in z.iter().enumerate() {
            let term = match e.u[c][j].checked_mul(zj) {
                Some(t) => t,
                None => return EqSolution::GiveUp,
            };
            acc = match acc.checked_add(term) {
                Some(v) => v,
                None => return EqSolution::GiveUp,
            };
        }
        *xc = acc;
    }
    EqSolution::Feasible(x)
}

#[cfg(test)]
impl HermiteNormalForm {
    /// Compute the canonical column-echelon (Hermite) normal form of
    /// `matrix` with checked arithmetic. Returns `None` when a magnitude
    /// or size guard trips (never a wrapped or malformed result).
    ///
    /// # Panics
    ///
    /// Panics only on ragged input (rows of differing length), which is a
    /// caller bug, not a data property.
    #[cfg(test)]
    pub(crate) fn try_compute(matrix: &[Vec<i64>]) -> Option<Self> {
        let cols = matrix.first().map_or(0, |r| r.len());
        let wide: Vec<Vec<i128>> = matrix
            .iter()
            .map(|row| {
                assert_eq!(
                    row.len(),
                    cols,
                    "try_compute: ragged matrix is a caller bug"
                );
                row.iter().map(|&v| i128::from(v)).collect()
            })
            .collect();
        let mut e = column_echelon(&wide, MAG_BOUND)?;
        // Canonical reduction: for every pivot row i (in order), reduce
        // each below-diagonal entry H[pr_i][j], j < i, modulo the row's
        // own pivot via `col_j <- col_j - k·col_i`. This leaves all rows
        // above i untouched (their entry in column i is zero – it is
        // right of their pivots), so a single top-down pass suffices.
        for i in 1..e.rank {
            let pr = e.pivot_rows[i];
            for j in 0..i {
                let d = e.h[pr][i];
                debug_assert!(d > 0, "pivot sign normalized during echelon");
                let k = e.h[pr][j].div_euclid(d);
                if k == 0 {
                    continue;
                }
                for row in e.h.iter_mut() {
                    let hi = row[i];
                    row[j] = row[j].checked_sub(k.checked_mul(hi)?)?;
                    fits(row[j], MAG_BOUND)?;
                }
                for row in e.u.iter_mut() {
                    let ui = row[i];
                    row[j] = row[j].checked_sub(k.checked_mul(ui)?)?;
                    fits(row[j], MAG_BOUND)?;
                }
            }
        }
        // Narrow back to i64 (guarded).
        let narrow = |v: i128| -> Option<i64> { i64::try_from(v).ok() };
        let mut matrix_i64 = Vec::with_capacity(e.h.len());
        for row in &e.h {
            let mut r = Vec::with_capacity(row.len());
            for &v in row {
                r.push(narrow(v)?);
            }
            matrix_i64.push(r);
        }
        let mut transform_i64 = Vec::with_capacity(e.u.len());
        for row in &e.u {
            let mut r = Vec::with_capacity(row.len());
            for &v in row {
                r.push(narrow(v)?);
            }
            transform_i64.push(r);
        }
        Some(HermiteNormalForm {
            matrix: matrix_i64,
            transform: transform_i64,
            pivot_rows: e.pivot_rows,
        })
    }
}

#[cfg(test)]
mod tests;
