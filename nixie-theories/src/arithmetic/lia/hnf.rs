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

/// Entry budget: systems larger than this defer to the caller's search.
const MAX_ENTRIES: usize = 200_000;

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

/// Column-echelon reduction state (shared by HNF computation and the
/// equality solver).
struct ColEchelon {
    h: Vec<Vec<i128>>,
    u: Vec<Vec<i128>>,
    pivot_rows: Vec<usize>,
    rank: usize,
}

/// Reduce `a` (rows × cols, row-major) to column-echelon form with the
/// unimodular column transform tracked in `u` (starts as the identity).
///
/// Invariant maintained: `orig_a · U_current = H_current`.
///
/// After the call: pivot columns are `0..rank`; pivot row `pivot_rows[i]`
/// has zeros right of column `i` and a positive pivot at column `i`.
/// Returns `None` when a magnitude/size guard trips.  All update
/// arithmetic is CHECKED: a Euclid step on entries within `mag` computes
/// products of at most `mag²` (fits `i128` for `mag ≤ 2^63`) and sums of
/// at most two such products, so a trip is always a guard decision,
/// never a wrapped intermediate.
fn column_echelon(a: &[Vec<i128>], mag: i128) -> Option<ColEchelon> {
    let rows = a.len();
    let cols = a.first().map_or(0, |r| r.len());
    if rows * cols > MAX_ENTRIES {
        return None;
    }
    let mut h: Vec<Vec<i128>> = a.to_vec();
    let mut u: Vec<Vec<i128>> = vec![vec![0i128; cols]; cols];
    for (i, row) in u.iter_mut().enumerate() {
        row[i] = 1;
    }
    let mut pivot_rows: Vec<usize> = Vec::new();

    for r in 0..rows {
        let cs = pivot_rows.len(); // pivot columns found so far
        // Euclid-reduce row r over the open columns cs..cols until at
        // most one nonzero entry remains, then install it as a pivot.
        loop {
            let mut nz = [usize::MAX, usize::MAX];
            for (i, &v) in h[r][cs..cols].iter().enumerate() {
                if v != 0 {
                    if nz[0] == usize::MAX {
                        nz[0] = cs + i;
                    } else {
                        nz[1] = cs + i;
                        break;
                    }
                }
            }
            if nz[1] == usize::MAX {
                break;
            }
            let (p, q) = (nz[0], nz[1]);
            let (a0, b0) = (h[r][p], h[r][q]);
            let (g, s, t) = ext_gcd(a0, b0);
            if g == 0 {
                // Both entries zero cannot happen here (nz only lists
                // nonzeros); defensive, keeps arithmetic total.
                break;
            }
            // Unimodular pair update (det = s·(a0/g) − t·(−b0/g) = 1):
            //   c_p' =  s·c_p + t·c_q
            //   c_q' = -(b0/g)·c_p + (a0/g)·c_q     (zeroes h[r][q])
            let (m11, m12) = (s, t);
            let (m21, m22) = (-b0 / g, a0 / g);
            // Checked throughout: the pair coefficients are bounded by
            // the entries' Bézout cofactors (≤ mag), so products stay
            // within `mag² ≤ 2^126`, and the sums of two products are
            // checked – an overflow here is a guard trip (`None`),
            // never a wrap.
            for row in h.iter_mut() {
                let (hp, hq) = (row[p], row[q]);
                row[p] = m11.checked_mul(hp)?.checked_add(m12.checked_mul(hq)?)?;
                row[q] = m21.checked_mul(hp)?.checked_add(m22.checked_mul(hq)?)?;
                fits(row[p], mag)?;
                fits(row[q], mag)?;
            }
            for row in u.iter_mut() {
                let (up, uq) = (row[p], row[q]);
                row[p] = m11.checked_mul(up)?.checked_add(m12.checked_mul(uq)?)?;
                row[q] = m21.checked_mul(up)?.checked_add(m22.checked_mul(uq)?)?;
                fits(row[p], mag)?;
                fits(row[q], mag)?;
            }
        }
        // Install the (at most one) remaining nonzero as the pivot at the
        // next column slot, swapping it into position.
        if let Some(p) = (cs..cols).find(|&c| h[r][c] != 0) {
            if p != cs {
                for row in h.iter_mut() {
                    row.swap(p, cs);
                }
                for row in u.iter_mut() {
                    row.swap(p, cs);
                }
            }
            if h[r][cs] < 0 {
                for row in h.iter_mut() {
                    row[cs] = -row[cs];
                }
                for row in u.iter_mut() {
                    row[cs] = -row[cs];
                }
            }
            pivot_rows.push(r);
        }
    }
    Some(ColEchelon {
        rank: pivot_rows.len(),
        h,
        u,
        pivot_rows,
    })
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
pub(crate) fn solve_integer_eq_system(a: &[Vec<i128>], b: &[i128]) -> EqSolution {
    let rows = a.len();
    if rows != b.len() {
        return EqSolution::GiveUp;
    }
    if rows == 1 {
        return solve_single_integer_eq(&a[0], b[0]);
    }
    solve_integer_eq_system_rows(a, b)
}

/// [`solve_integer_eq_system`] by the column-echelon reduction itself (the
/// path every system of two or more rows takes, and the reference the
/// one-row chain is tested against).
fn solve_integer_eq_system_rows(a: &[Vec<i128>], b: &[i128]) -> EqSolution {
    let Some(e) = column_echelon(a, MAG_BOUND_SOLVE) else {
        return EqSolution::GiveUp;
    };
    let cols = e.u.len();
    // Forward substitution over pivot rows in pivot order: pivot row i
    // reads sum_{j<=i} H[pr_i][j]·y_j = b[pr_i]; y_i is uniquely
    // determined by y_0..y_{i-1}.
    let mut z = vec![0i128; e.rank];
    for (i, &pr) in e.pivot_rows.iter().enumerate() {
        // `b[pr]` is an `i64`-range input (`IntEquation::rhs`); the
        // accumulator below is CHECKED-only (exact within `i128`) – the
        // historical `fits` here is what refused every wide-constant
        // system before the first pivot.
        let mut val = b[pr];
        for (j, &zj) in z.iter().enumerate() {
            let term = match e.h[pr][j].checked_mul(zj) {
                Some(t) => t,
                None => return EqSolution::GiveUp,
            };
            val = match val.checked_sub(term) {
                Some(v) => v,
                None => return EqSolution::GiveUp,
            };
        }
        let d = e.h[pr][i];
        if d == 0 {
            return EqSolution::GiveUp;
        }
        if val % d != 0 {
            // Lineage: the failing effective row is `pr` after
            // substituting the earlier pivots, so every pivot row that
            // fed a z value (transitively) is responsible.
            let mut core: Vec<usize> = e.pivot_rows[..=i].to_vec();
            core.sort_unstable();
            core.dedup();
            return EqSolution::Infeasible(core);
        }
        z[i] = val / d;
    }
    // Consistency rows: non-pivot rows must be satisfied (their entries
    // live only in pivot columns by the echelon invariant).
    for (w, row) in e.h.iter().enumerate() {
        if e.pivot_rows.contains(&w) {
            continue;
        }
        let mut sum: i128 = 0;
        for (j, &zj) in z.iter().enumerate() {
            let term = match row[j].checked_mul(zj) {
                Some(t) => t,
                None => return EqSolution::GiveUp,
            };
            sum = match sum.checked_add(term) {
                Some(v) => v,
                None => return EqSolution::GiveUp,
            };
        }
        if sum != b[w] {
            // The consistency row failed on its own; the earlier pivots
            // determined z, so their lineage is responsible too.
            let mut core: Vec<usize> = vec![w];
            core.extend_from_slice(&e.pivot_rows);
            core.sort_unstable();
            core.dedup();
            return EqSolution::Infeasible(core);
        }
    }
    // Witness: y = [z; 0] over the transformed columns, x = U·y.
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

/// [`solve_integer_eq_system`] for one equation `Σⱼ aⱼ·xⱼ = b`: the gcd
/// chain the column-echelon reduction of a single row performs, without
/// its transform.  The reduction keeps a `cols × cols` unimodular matrix
/// and rewrites every column of it at each Euclid step, which for one row
/// of width n is n steps over n columns – 92 % of a run on the single wide
/// sum `x_0 + … + x_n = n` (issue #80).  Of that transform a verdict or a
/// witness reads the pivot column alone – the one that accumulates the
/// Bézout vector `s` with `Σⱼ sⱼ·aⱼ = g` – and every other column is zero
/// in the row after its step, so it can never become a pivot; its largest
/// entry is what the general path's magnitude guard reads, and it is read
/// here without the column.  Verdict (`Infeasible` iff `g ∤ b`), witness
/// (`xⱼ = (b/g)·sⱼ`, the general path's coefficients term for term), core
/// (`[0]`) and every guard are the general path's.
fn solve_single_integer_eq(row: &[i128], b: i128) -> EqSolution {
    let cols = row.len();
    if cols > MAX_ENTRIES {
        return EqSolution::GiveUp;
    }
    let mag = MAG_BOUND_SOLVE;
    // The pivot column of the transform, by original column: the running
    // Bézout vector.  `kept` lists the columns it holds an entry for (the
    // rows of the transform the general path's step rewrites to a nonzero).
    let mut s: Vec<i128> = vec![0i128; cols];
    let mut kept: Vec<usize> = Vec::new();
    // The largest magnitude among those entries: exactly the largest entry
    // the discarded column of the next step would hold, once scaled.
    let mut largest: i128 = 0;
    let mut g: i128 = 0;
    let mut started = false;
    for (q, &aq) in row.iter().enumerate() {
        if aq == 0 || !started {
            if aq != 0 {
                // The first nonzero column is the pivot column, as the
                // identity column it starts as.
                g = aq;
                s[q] = 1;
                kept.push(q);
                largest = 1;
                started = true;
            }
            continue;
        }
        let (g_new, m11, m12) = ext_gcd(g, aq);
        if g_new == 0 {
            break;
        }
        let (m21, m22) = (-aq / g_new, g / g_new);
        // The row: the pivot takes `g_new`, the step's column zero.
        if fits(g_new, mag).is_none() {
            return EqSolution::GiveUp;
        }
        // The transform's step column, which is never read again: `m21` at
        // every row the pivot column holds and `m22` at its own.
        let dead_largest = match m21.checked_mul(largest) {
            Some(product) => product,
            None => return EqSolution::GiveUp,
        };
        if fits(dead_largest, mag).is_none() || fits(m22, mag).is_none() {
            return EqSolution::GiveUp;
        }
        // The transform's pivot column: `m11·s + m12·(identity column q)`.
        // Every entry is replaced by its scaled self, so the largest
        // magnitude is taken over the scaled entries alone.
        let mut scaled_largest: i128 = 0;
        for &c in &kept {
            let scaled = match m11.checked_mul(s[c]) {
                Some(scaled) => scaled,
                None => return EqSolution::GiveUp,
            };
            if fits(scaled, mag).is_none() {
                return EqSolution::GiveUp;
            }
            s[c] = scaled;
            scaled_largest = scaled_largest.max(scaled.abs());
        }
        largest = scaled_largest;
        if fits(m12, mag).is_none() {
            return EqSolution::GiveUp;
        }
        s[q] = m12;
        largest = largest.max(m12.abs());
        kept.push(q);
        g = g_new;
    }
    // The pivot is normalized positive, its column negated with it.
    if g < 0 {
        for &c in &kept {
            s[c] = -s[c];
        }
        g = -g;
    }
    // Forward substitution over the one pivot row, then the consistency
    // rows (none but the pivot's own when the row is all zero).
    let z0 = if g == 0 {
        if b == 0 {
            return EqSolution::Feasible(vec![0i128; cols]);
        }
        return EqSolution::Infeasible(vec![0]);
    } else if b % g != 0 {
        return EqSolution::Infeasible(vec![0]);
    } else {
        b / g
    };
    // Witness: `x = U·y` with `y = (z0, 0, …)`, i.e. the pivot column
    // scaled – the one product of the general path's witness loop.
    let mut x = vec![0i128; cols];
    for &c in &kept {
        x[c] = match s[c].checked_mul(z0) {
            Some(product) => product,
            None => return EqSolution::GiveUp,
        };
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
