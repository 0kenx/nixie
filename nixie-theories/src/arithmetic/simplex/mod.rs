// Copyright 2026 COOLJAPAN OU (Team KitaSan)
// SPDX-License-Identifier: Apache-2.0

/// Diagnostic-only flag, fixed for the process like the SAT tracing flags.
/// Bound writes are a hot path: do not scan the process environment per write.
fn bound_tripwire_enabled() -> bool {
    static ENABLED: crate::prelude::OnceLock<bool> = crate::prelude::OnceLock::new();
    *ENABLED.get_or_init(|| crate::env::get("NIXIE_BOUND_TRIPWIRE").is_ok())
}

/// `NIXIE_S6_NDIR2=1` – the general narrow direction-2 derivation in
/// [`Simplex::propagate_bounds_in`] (read once per process like
/// `bound_tripwire_enabled`; that pass runs per final-check fixpoint round).
fn slice6_ndir2_enabled() -> bool {
    static ENABLED: crate::prelude::OnceLock<bool> = crate::prelude::OnceLock::new();
    *ENABLED.get_or_init(|| crate::env::get("NIXIE_S6_NDIR2").as_deref() == Ok("1"))
}

/// `NIXIE_S6_PINNED=0` – opts OUT of the pinned-basic direction-2
/// derivation (default on; read once per process).
fn slice6_pinned_enabled() -> bool {
    static ENABLED: crate::prelude::OnceLock<bool> = crate::prelude::OnceLock::new();
    *ENABLED.get_or_init(|| crate::env::get("NIXIE_S6_PINNED").map_or(true, |v| v != "0"))
}

/// Diagnosis counters of the slice-6 candidate scan
/// ([`Simplex::propagate_bounds_in`]), printed by the CLI's `--stats`
/// (`; stats s6: ...`): how often a pass ran, how often it had to walk the
/// narrow tableau for marked rows, and how many rows the walks that were
/// skipped would have visited.  Plain atomics, bumped once per pass (a
/// final-check-round cadence – never a bound write); the enum indexes the
/// array.
#[derive(Clone, Copy)]
pub enum S6ScanKind {
    /// Passes run.
    Passes,
    /// Passes that walked the narrow tableau (a global input changed, or a
    /// row had been marked since the previous pass).
    Scans,
    /// Tableau rows the skipped walks would have visited.
    RowsSkipped,
    /// Sentinel: the number of counter kinds.
    KindCount,
}

/// The slice-6 scan counters themselves (see [`S6ScanKind`]).
pub static S6_SCAN_TRACE: [core::sync::atomic::AtomicU64; S6ScanKind::KindCount as usize] =
    [const { core::sync::atomic::AtomicU64::new(0) }; S6ScanKind::KindCount as usize];

/// Add `n` to a [`S6ScanKind`] counter.
#[inline]
fn s6_scan_trace_add(kind: S6ScanKind, n: u64) {
    use core::sync::atomic::Ordering;
    S6_SCAN_TRACE[kind as usize].fetch_add(n, Ordering::Relaxed);
}

use super::delta::{BigDeltaRational, BoundValue, DeltaRational};
use crate::config::SimplexConfig;
use crate::prelude::Arc;
use crate::prelude::*;
#[cfg(feature = "profiling")]
use nixie_core::profiling::{ProfilingCategory, ScopedTimer};
use num_rational::Rational64;
use num_traits::{One, Signed, Zero};
use smallvec::SmallVec;
/// Variable index
pub type VarId = u32;

/// Tableau rows and basic-variable flags captured at one decision scope.
///
/// Rows are `Arc`-shared so a snapshot is a *shallow* map clone and a pivot
/// Canonical identity of a linear form: terms sorted by VarId with merged
/// coefficients and zero coefficients dropped, plus the constant.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct LinKey {
    terms: Vec<(VarId, Rational64)>,
    constant: Rational64,
}

/// Canonical identity of an EXACT (wide) linear form: terms sorted by
/// VarId with zero coefficients dropped, plus the exact constant.  The
/// content-addressing key for the wide store – the wide channel's
/// counterpart of [`LinKey`]: without it every rebuild round's re-assert
/// minted a FRESH wide row for identical content (measured ~150
/// near-duplicates on one gap-survey member, each pivoted and classified
/// by every convergence pass – item 91's zoo).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct BigLinKey {
    terms: Vec<(VarId, num_rational::BigRational)>,
    constant: num_rational::BigRational,
}

impl BigLinKey {
    fn of(expr: &BigLinExpr) -> Self {
        let mut terms: Vec<(VarId, num_rational::BigRational)> = expr
            .terms
            .iter()
            .filter(|(_, c)| !c.is_zero())
            .cloned()
            .collect();
        terms.sort_by_key(|(v, _)| *v);
        BigLinKey {
            terms,
            constant: expr.constant.clone(),
        }
    }
}

/// Throwaway diagnostic counters for the theory-combination probe-cost
/// investigation (gated on `std`; print on `NIXIE_DIAG`).
#[cfg(feature = "std")]
pub mod diag {
    use std::cell::Cell;
    use std::sync::atomic::{AtomicU64, Ordering};
    // stateless: a diagnostic probe marker (whether the current check is a probe), read by the counters.
    std::thread_local! { static PROBE: Cell<bool> = const { Cell::new(false) }; }
    pub static CHECKS_TOTAL: AtomicU64 = AtomicU64::new(0);
    // stateless: a diagnostic probe marker (whether the current check is a probe), read by the counters.
    pub static CHECKS_PROBE: AtomicU64 = AtomicU64::new(0);
    pub static CRASH_TOTAL: AtomicU64 = AtomicU64::new(0);
    pub static CRASH_PROBE: AtomicU64 = AtomicU64::new(0);
    pub static PIVOTS_TOTAL: AtomicU64 = AtomicU64::new(0);
    pub static PIVOTS_PROBE: AtomicU64 = AtomicU64::new(0);
    pub static CRASH_NS: AtomicU64 = AtomicU64::new(0);
    pub static FEASIBLE_NS: AtomicU64 = AtomicU64::new(0);
    /// Scoped wall-clock timer that adds elapsed nanos to `target` on drop
    /// (so early returns in the timed function are covered).
    pub struct Timer {
        start: nixie_time::Instant,
        target: &'static AtomicU64,
    }
    impl Timer {
        pub fn new(target: &'static AtomicU64) -> Self {
            Self {
                start: nixie_time::Instant::now(),
                target,
            }
        }
    }
    impl Drop for Timer {
        fn drop(&mut self) {
            self.target
                .fetch_add(self.start.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
    }
    #[inline]
    fn probe() -> bool {
        PROBE.with(|p| p.get())
    }
    pub fn reset() {
        for c in [
            &CHECKS_TOTAL,
            &CHECKS_PROBE,
            &CRASH_TOTAL,
            &CRASH_PROBE,
            &PIVOTS_TOTAL,
            &PIVOTS_PROBE,
        ] {
            c.store(0, Ordering::Relaxed);
        }
        CRASH_NS.store(0, Ordering::Relaxed);
        FEASIBLE_NS.store(0, Ordering::Relaxed);
    }
    pub(crate) fn inc_check() {
        CHECKS_TOTAL.fetch_add(1, Ordering::Relaxed);
        if probe() {
            CHECKS_PROBE.fetch_add(1, Ordering::Relaxed);
        }
    }
    pub(crate) fn inc_crash() {
        CRASH_TOTAL.fetch_add(1, Ordering::Relaxed);
        if probe() {
            CRASH_PROBE.fetch_add(1, Ordering::Relaxed);
        }
    }
    pub(crate) fn inc_pivot() {
        PIVOTS_TOTAL.fetch_add(1, Ordering::Relaxed);
        if probe() {
            PIVOTS_PROBE.fetch_add(1, Ordering::Relaxed);
        }
    }
    pub fn print() {
        let (ct, cp, krt, krp, pt, pp, cns, fns) = (
            CHECKS_TOTAL.load(Ordering::Relaxed),
            CHECKS_PROBE.load(Ordering::Relaxed),
            CRASH_TOTAL.load(Ordering::Relaxed),
            CRASH_PROBE.load(Ordering::Relaxed),
            PIVOTS_TOTAL.load(Ordering::Relaxed),
            PIVOTS_PROBE.load(Ordering::Relaxed),
            CRASH_NS.load(Ordering::Relaxed),
            FEASIBLE_NS.load(Ordering::Relaxed),
        );
        let npc = ct.saturating_sub(cp);
        let npp = pt.saturating_sub(pp);
        let per_probe = if cp > 0 {
            pp as f64 / cp as f64
        } else {
            f64::NAN
        };
        let per_solve = if npc > 0 {
            npp as f64 / npc as f64
        } else {
            f64::NAN
        };
        let ratio = if per_solve > 0.0 {
            per_probe / per_solve
        } else {
            f64::NAN
        };
        let crash_per = if krt > 0 {
            cns as f64 / krt as f64
        } else {
            0.0
        };
        let feas_per = if ct > 0 { fns as f64 / ct as f64 } else { 0.0 };
        tracing::debug!(
            "[diag] checks total={} probe={} | crash_basis total={} probe={} | pivots total={} probe={}",
            ct,
            cp,
            krt,
            krp,
            pt,
            pp
        );
        tracing::debug!(
            "[diag] pivots/check: probe={:.1}  solve={:.1}  ratio={:.2}x",
            per_probe,
            per_solve,
            ratio
        );
        tracing::debug!(
            "[diag] ns/call: crash_basis={:.0}  make_feasible={:.0}",
            crash_per,
            feas_per
        );
    }
    /// Print timing shares against the total solve wall-clock.
    pub fn print_timing(total_ns: u64) {
        let cns = CRASH_NS.load(Ordering::Relaxed);
        let fns = FEASIBLE_NS.load(Ordering::Relaxed);
        let tf = fns as f64 / total_ns as f64 * 100.0;
        let tc = cns as f64 / total_ns as f64 * 100.0;
        let tms = total_ns as f64 / 1_000_000.0;
        tracing::debug!(
            "[diag] wall={:.0}ms  crash_basis={:.1}%  make_feasible={:.1}%",
            tms,
            tc,
            tf
        );
    }
}
/// GCD of two `i128` values (used by the checked-rational helpers below to
/// reduce results computed via `i128` intermediates before narrowing back
/// to `i64`).
fn gcd_i128(a: i128, b: i128) -> i128 {
    let a = a.abs();
    let b = b.abs();
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    // Both operands inside `u64`: run the fast 64-bit kernel instead of
    // software 128-bit modulo (`__umodti3` dominated pivot cycles on
    // dense LIA rows before this delegation).  NOTE: the range check is
    // u64, and the kernel takes u64 – an `as i64` here would TRUNCATE
    // values in (i64::MAX, u64::MAX] (the wide-literal regressions caught
    // exactly that cast).
    if a <= u64::MAX as i128 && b <= u64::MAX as i128 {
        return gcd_u64(a as u64, b as u64) as i128;
    }
    // Power-of-two operand: gcd(2^j, 2^k·m) = 2^min(j,k), one shift.
    let za = a.trailing_zeros();
    let zb = b.trailing_zeros();
    let is_pow2 = |v: i128, tz: u32| v == 1i128 << tz;
    if is_pow2(a, za) || is_pow2(b, zb) {
        return 1i128 << za.min(zb);
    }
    let (mut a, mut b) = (a >> za, b >> zb);
    let k = za.min(zb);
    loop {
        if a > b {
            core::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << k;
        }
        b >>= b.trailing_zeros();
    }
}
/// Euclidean GCD on `i64` – hardware division, no software 128-bit path.
/// `gcd_i128` above stays for the genuine wide case.
///
/// Uses the binary (Stein) algorithm on `u64`: the Euclidean loop's chained
/// `idiv`s have ~40-cycle latency each and dominate the pivot loop when the
/// tableau is rational-dense; shift/subtract iterations are a few cycles and
/// the whole gcd runs in a fraction of the divisions' latency for the mixed
/// magnitudes pivot coefficients take.
fn gcd_i64(a: i64, b: i64) -> i64 {
    gcd_u64(a.unsigned_abs(), b.unsigned_abs()) as i64
}

/// The binary-gcd kernel (shift/subtract) with the power-of-two operand
/// fast path: gcd(2^j, 2^k·m) = 2^min(j,k) for odd m – one shift, no loop.
/// Measured on the CAV post-cut substitution mass: 37% of all calls carry
/// an operand of exactly 1 and 58% a power of two; each was paying the
/// full binary loop (tens of iterations) to rediscover this.
fn gcd_u64(mut x: u64, mut y: u64) -> u64 {
    if x == 0 {
        return y;
    }
    if y == 0 {
        return x;
    }
    let zx = x.trailing_zeros();
    let zy = y.trailing_zeros();
    if x.is_power_of_two() || y.is_power_of_two() {
        return 1u64 << zx.min(zy);
    }
    x >>= zx;
    y >>= zy;
    let k = zx.min(zy);
    // Both operands are odd from here on, so their difference is even and
    // every subtraction is followed by at least one shift.
    loop {
        if x > y {
            core::mem::swap(&mut x, &mut y);
        }
        y -= x;
        if y == 0 {
            return x << k;
        }
        y >>= y.trailing_zeros();
    }
}

/// Modular inverse of `a` modulo `m` (`m > 1`), `None` when not coprime.
/// Extended Euclid over `i128`; the ring fixup lands the result in `0..m`.
fn mod_inverse_i64(a: i64, m: i64) -> Option<i64> {
    if m <= 1 {
        return None;
    }
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: i128 = m as i128;
    let mut new_r: i128 = (a as i128).rem_euclid(m as i128);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None; // not coprime
    }
    Some(t.rem_euclid(m as i128) as i64)
}

/// Fused `x + f·y` on `Rational64` – the exact operation the pivot
/// substitution performs per term.  The integer fast path (`f`, `y` and `x`
/// all integral) is two checked `i64` multiplies/adds and *no gcd at all*;
/// the general path reduces `f·y` cross-wise (GMP `mpq` shape) and adds via
/// the least common multiple.  Semantically identical to
/// `checked_add_r64(x, checked_mul_r64(f, y)?)?` – the fusion only removes
/// intermediate reductions.
/// Scale an exact row (terms + constant) back into `Rational64` width by a
/// POSITIVE factor: normalize to integer coefficients (multiply by the
/// denominators' LCM), then divide by a common denominator chosen so that
/// every REDUCED fraction fits – a power of two sized from the maximum
/// magnitude, extended with SMALL ODD PRIME factors stripped from that
/// maximum (an odd numerator beyond `i64::MAX` is not fixed by any power
/// of two: the fraction is irreducible, so `3·i64::MAX` needs the factor
/// 3). A magnitude with no small odd factor left (a `2^100`-scale prime)
/// is unrepresentable at every scale – `None` (the honest fallback).
///
/// The result is the same linear row up to a POSITIVE scalar multiple:
/// zero bounds are preserved (the constraint encoding's invariant), so
/// callers may substitute it freely wherever the row is only ever
/// compared to zero. Shared by the simplex's wide-row intern and the
/// linear parse's exact retry (wide coefficients).
pub fn scale_exact_row<K: Copy>(
    terms: &[(K, num_rational::BigRational)],
    constant: &num_rational::BigRational,
) -> Option<(Vec<(K, Rational64)>, Rational64)> {
    use num_traits::One;
    // LCM of all denominators (terms + constant).
    let mut lcm = num_bigint::BigInt::one();
    for (_, c) in terms {
        lcm = num_integer::lcm(lcm, c.denom().clone());
    }
    lcm = num_integer::lcm(lcm, constant.denom().clone());
    // Integer-normalize.
    let int_terms: Vec<(K, num_bigint::BigInt)> = terms
        .iter()
        .map(|(v, c)| (*v, c.numer() * (&lcm / c.denom())))
        .collect();
    let int_const = constant.numer() * (&lcm / constant.denom());
    // Max magnitude drives the common denominator.
    let max_mag = int_terms
        .iter()
        .map(|(_, n)| n.abs())
        .chain(core::iter::once(int_const.abs()))
        .max()
        .unwrap_or_else(num_bigint::BigInt::zero);
    let bits = max_mag.bits();
    // A numerator fits i64 iff it is < 2^63; keep 62 bits of headroom
    // for sign and reduction.
    let shift = bits.saturating_sub(62);
    let mut denom = num_bigint::BigInt::one() << shift;
    // Odd-factor relief: what must fit is the REDUCED numerator of
    // `max_mag / denom` – for an ODD numerator a power-of-two denominator
    // cancels nothing, so small odd primes are pulled into the
    // denominator until the reduced numerator fits.
    if !max_mag.is_zero() {
        const SMALL_PRIMES: [u64; 11] = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
        'strip: loop {
            let reduced = num_rational::BigRational::new(max_mag.clone(), denom.clone());
            if reduced.numer().bits() <= 62 {
                break;
            }
            for &p in &SMALL_PRIMES {
                let pb = num_bigint::BigInt::from(p);
                if (reduced.numer() % &pb).is_zero() {
                    denom *= pb;
                    continue 'strip;
                }
            }
            break;
        }
        let reduced = num_rational::BigRational::new(max_mag.clone(), denom.clone());
        if reduced.numer().bits() > 62 {
            return None; // no small-odd-factor relief: unrepresentable
        }
    }
    // Narrow through the REDUCED exact fraction, never the raw pair.
    let narrow_coef = |n: &num_bigint::BigInt| -> Option<Rational64> {
        let r = num_rational::BigRational::new(n.clone(), denom.clone());
        narrow_big_r64(&r)
    };
    let constant_out = narrow_coef(&int_const)?;
    let mut out = Vec::with_capacity(int_terms.len());
    for (v, n) in &int_terms {
        if !n.is_zero() {
            out.push((*v, narrow_coef(n)?));
        }
    }
    Some((out, constant_out))
}

/// Widen a `Rational64` to an exact `BigRational` (the exact-retry paths).
/// Whether a bound's justification set carries the branch case-split
/// sentinel: such bounds are SEARCH-LOCAL (scoped by push/pop, justified
/// by no atom), so a derivation through them is only valid inside that
/// branch (the `gomory_cut` rule).
fn bound_is_branch_local(b: &Bound) -> bool {
    b.reason == super::solver::BRANCH_REASON
        || b.aux_reasons.contains(&super::solver::BRANCH_REASON)
}

fn big_r64(r: &Rational64) -> num_rational::BigRational {
    num_rational::BigRational::new(
        num_bigint::BigInt::from(*r.numer()),
        num_bigint::BigInt::from(*r.denom()),
    )
}

/// Narrow an exact `BigRational` back to `Rational64`; `None` when the
/// final genuinely does not fit (the honest give-up – intermediates may
/// overflow while finals fit, so only the *final* is refused).
fn narrow_big_r64(r: &num_rational::BigRational) -> Option<Rational64> {
    Some(Rational64::new(
        num_traits::ToPrimitive::to_i64(r.numer())?,
        num_traits::ToPrimitive::to_i64(r.denom())?,
    ))
}

/// Checked `DeltaRational · Rational64` (both components), used by the
/// pivot's delta-propagation.  `None` on overflow – callers must re-derive
/// rather than store a wrapped (wrong) assignment.
fn checked_mul_delta(d: DeltaRational, c: Rational64) -> Option<DeltaRational> {
    Some(DeltaRational {
        real: checked_mul_r64(d.real, c)?,
        delta: checked_mul_r64(d.delta, c)?,
    })
}

/// Checked `DeltaRational + DeltaRational`; see [`checked_mul_delta`].
/// Checked `DeltaRational - DeltaRational` (both components), `None` on
/// overflow.
fn checked_sub_delta(a: DeltaRational, b: DeltaRational) -> Option<DeltaRational> {
    Some(DeltaRational {
        real: checked_sub_r64(a.real, b.real)?,
        delta: checked_sub_r64(a.delta, b.delta)?,
    })
}

fn checked_add_delta(a: DeltaRational, b: DeltaRational) -> Option<DeltaRational> {
    Some(DeltaRational {
        real: checked_add_r64(a.real, b.real)?,
        delta: checked_add_r64(a.delta, b.delta)?,
    })
}

fn checked_mul_add_r64(x: Rational64, f: Rational64, y: Rational64) -> Option<Rational64> {
    if x.denom() == &1 && f.denom() == &1 && y.denom() == &1 {
        let fy = f.numer().checked_mul(*y.numer())?;
        return Rational64::new_raw(x.numer().checked_add(fy)?, 1).into();
    }
    let prod = checked_mul_r64(f, y)?;
    checked_add_r64(x, prod)
}

/// Checked evaluation operations with the *same overflow boundary* as the
/// num-rational traits. Integer operands need no gcd or normalization:
/// `(n, 1)` is already canonical, including zero and `i64::MIN`.
/// Fractional operands keep the original implementation. The wider-intermediate
/// helpers below have a different failure contract and cannot replace these
/// without changing when callers retry exact evaluation or decline a bound.
#[inline]
fn checked_eval_mul(a: &Rational64, b: &Rational64) -> Option<Rational64> {
    if a.denom() == &1 && b.denom() == &1 {
        return Some(Rational64::new_raw(a.numer().checked_mul(*b.numer())?, 1));
    }
    num_traits::CheckedMul::checked_mul(a, b)
}

#[inline]
fn checked_eval_add(a: &Rational64, b: &Rational64) -> Option<Rational64> {
    if a.denom() == &1 && b.denom() == &1 {
        return Some(Rational64::new_raw(a.numer().checked_add(*b.numer())?, 1));
    }
    num_traits::CheckedAdd::checked_add(a, b)
}

/// Build a fully-reduced `Rational64` from an `i128` numerator/denominator
/// pair, returning `None` if the reduced value does not fit back into
/// `i64`. All of the checked-rational helpers below route through this so
/// that a value which cannot be represented as a `Rational64` is reported
/// as `None` (overflow) rather than silently truncated.
///
/// Fast path: when both components already fit in `i64` – which is the
/// overwhelming common case, since tableau coefficients only grow past
/// `i64` after long pivot chains – the reduction stays entirely in `i64`,
/// whose Euclidean gcd compiles to hardware `idiv`.  Routing those through
/// the `i128` gcd instead dominated pivot runtime on dense LIA rows
/// (CAV_2009: ~75% of cycles in `__umodti3`/`u128_div_rem`, the software
/// 128-bit division the `i128` gcd lowers to).
pub(crate) fn checked_ratio_i128(numer: i128, denom: i128) -> Option<Rational64> {
    if denom == 0 {
        return None;
    }
    // Canonical sign first (numerator carries the sign, denominator > 0):
    // callers such as `checked_div_r64` build the denominator from another
    // rational's *numerator*, so negative denominators arrive here
    // routinely, and every one of them would take the software-128-bit
    // path even when the magnitude is tiny.
    let (numer, denom) = if denom < 0 {
        (-numer, -denom)
    } else {
        (numer, denom)
    };
    // Fast path when both components already fit `i64` (the common case):
    // the reduction stays in `i64`, whose Euclidean gcd compiles to
    // hardware division.  Routing those through the `i128` gcd instead
    // dominated pivot runtime on dense LIA rows (the software 128-bit
    // division it lowers to was ~75% of cycles on CAV_2009).
    if numer >= i64::MIN as i128 && numer <= i64::MAX as i128 && denom <= i64::MAX as i128 {
        let mut n = numer as i64;
        let mut d = denom as i64;
        let g = gcd_i64(n, d);
        if g > 1 {
            n /= g;
            d /= g;
        }
        return Some(Rational64::new_raw(n, d));
    }
    let g = gcd_i128(numer, denom);
    let g = if g == 0 { 1 } else { g };
    let n = numer / g;
    let d = denom / g;
    if !(i64::MIN as i128..=i64::MAX as i128).contains(&n) || d > i64::MAX as i128 {
        return None;
    }
    // `new_raw` (not `new`): already reduced above, denominator > 0.
    Some(Rational64::new_raw(n as i64, d as i64))
}
/// Checked rational multiplication: `a * b`, via `i128` intermediates.
/// Returns `None` on overflow instead of silently wrapping (the `i64`-based
/// `Rational64` multiplication used by `num-rational`'s `Mul` impl does not
/// check for overflow: it panics in debug builds and silently wraps to a
/// wrong coefficient in release builds).
pub(crate) fn checked_mul_r64(a: Rational64, b: Rational64) -> Option<Rational64> {
    // Cross-wise pre-reduction (the classic exact-rational multiply, as in
    // GMP's `mpq_mul`): cancel gcd(an, bd) and gcd(bn, ad) BEFORE the two
    // multiplies.  The raw cross-products then stay inside `i64` far longer
    // – with denominators around 10⁹ the naive product already exceeds
    // `i64` and every multiply fell into the software-128-bit path (47% of
    // all pivot rationals on CAV_2009), while the reduced products fit.
    // Every division is exact (by the gcd), so the result is identical up
    // to the final `new_raw` canonical form; any overflow falls through to
    // the `i128` general path.
    let (mut an, mut ad) = (*a.numer(), *a.denom());
    let (mut bn, mut bd) = (*b.numer(), *b.denom());
    let g1 = gcd_i64(an, bd);
    if g1 > 1 {
        an /= g1;
        bd /= g1;
    }
    let g2 = gcd_i64(bn, ad);
    if g2 > 1 {
        bn /= g2;
        ad /= g2;
    }
    if let (Some(n), Some(d)) = (an.checked_mul(bn), ad.checked_mul(bd)) {
        return Some(Rational64::new_raw(n, d));
    }
    let numer = (*a.numer() as i128).checked_mul(*b.numer() as i128)?;
    let denom = (*a.denom() as i128).checked_mul(*b.denom() as i128)?;
    checked_ratio_i128(numer, denom)
}
/// Checked rational division: `a / b`. Returns `None` if `b` is zero or the
/// result overflows `i64` after reduction.
pub(crate) fn checked_div_r64(a: Rational64, b: Rational64) -> Option<Rational64> {
    if b.numer() == &0 {
        return None;
    }
    let numer = (*a.numer() as i128).checked_mul(*b.denom() as i128)?;
    let denom = (*a.denom() as i128).checked_mul(*b.numer() as i128)?;
    checked_ratio_i128(numer, denom)
}
/// Checked rational addition: `a + b`. Returns `None` on overflow.
/// Checked `Rational64` subtraction, `None` on overflow (num-rational has
/// no `checked_sub`; subtract via `a + (−b)` with both steps checked).
pub(crate) fn checked_sub_r64(a: Rational64, b: Rational64) -> Option<Rational64> {
    let nb = checked_neg_r64(b)?;
    checked_add_r64(a, nb)
}

pub(crate) fn checked_add_r64(a: Rational64, b: Rational64) -> Option<Rational64> {
    // Integer fast path: plain checked `i64` add.
    if a.denom() == &1 && b.denom() == &1 {
        return Rational64::new_raw(a.numer().checked_add(*b.numer())?, 1).into();
    }
    // Same-denominator fast path: add numerators, keep the denominator.
    if a.denom() == b.denom() {
        let numer = a.numer().checked_add(*b.numer())?;
        let denom = *a.denom();
        return if denom == 1 {
            Rational64::new_raw(numer, 1).into()
        } else {
            checked_ratio_i128(numer as i128, denom as i128)
        };
    }
    // Least-common-multiple denominators (GMP `mpq_add` shape): scale each
    // numerator by `lcm/dᵢ` instead of cross-multiplying by the *other*
    // denominator, so the common case (one denominator divides the other)
    // needs no product at all and the general case needs products around
    // `lcm`, not `d₁·d₂`.
    let (d1, d2) = (*a.denom(), *b.denom());
    let g = gcd_i64(d1, d2);
    let l2 = d2 / g;
    let l1 = d1 / g;
    if let (Some(s1), Some(s2), Some(denom)) = (
        a.numer().checked_mul(l2),
        b.numer().checked_mul(l1),
        d1.checked_mul(l2),
    ) && let Some(numer) = s1.checked_add(s2)
    {
        let gr = gcd_i64(numer, denom);
        if gr > 1 {
            return Some(Rational64::new_raw(numer / gr, denom / gr));
        }
        return Some(Rational64::new_raw(numer, denom));
    }
    let ad = (*a.numer() as i128).checked_mul(*b.denom() as i128)?;
    let cb = (*b.numer() as i128).checked_mul(*a.denom() as i128)?;
    let numer = ad.checked_add(cb)?;
    let denom = (*a.denom() as i128).checked_mul(*b.denom() as i128)?;
    checked_ratio_i128(numer, denom)
}
/// Checked rational negation: `-a`. Only fails for the `i64::MIN` edge
/// case, whose absolute value has no positive `i64` representation.
fn checked_neg_r64(a: Rational64) -> Option<Rational64> {
    let n = (*a.numer() as i128).checked_neg()?;
    if !(i64::MIN as i128..=i64::MAX as i128).contains(&n) {
        return None;
    }
    // `new_raw`: negating the numerator preserves the reduced form and the
    // denominator is already positive.
    Some(Rational64::new_raw(n as i64, *a.denom()))
}
/// Checked rational reciprocal: `1 / a`. Returns `None` if `a` is zero.
fn checked_recip_r64(a: Rational64) -> Option<Rational64> {
    if a.numer() == &0 {
        return None;
    }
    checked_ratio_i128(*a.denom() as i128, *a.numer() as i128)
}
/// Split a full reason list into `(primary, auxiliary)`, deduplicating so a
/// reason never appears twice. Returns `None` for an empty list (a derived
/// bound with no recorded antecedent is not applied rather than fabricating a
/// reason).
fn split_reasons(reasons: SmallVec<[u32; 4]>) -> Option<(u32, SmallVec<[u32; 4]>)> {
    let mut iter = reasons.into_iter();
    let primary = iter.next()?;
    let mut aux: SmallVec<[u32; 4]> = SmallVec::new();
    for r in iter {
        if r != primary && !aux.contains(&r) {
            aux.push(r);
        }
    }
    Some((primary, aux))
}
/// An exact (`BigRational`) linear expression – the wide-row storage of
/// [`Simplex::wide_rows`]. Same shape as [`LinExpr`]; never narrowed
/// (that is the point: at least one coefficient or the constant does not
/// fit `Rational64`).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct BigLinExpr {
    /// Terms: (variable, exact coefficient)
    pub terms: Vec<(VarId, num_rational::BigRational)>,
    /// Constant term
    pub constant: num_rational::BigRational,
}

/// How the slack interned by [`Simplex::intern_row_reported`] relates to
/// the linear form the caller requested – the datum every
/// integrality-sensitive consumer of a row slack needs.
///
/// Every constraint this encoding asserts on a row slack is a ZERO bound
/// (`slack <= 0`, `slack >= 0`, `slack = 0`), and a positive rescale
/// preserves zero bounds, so both modes carry identical CONSTRAINT
/// semantics. The difference is what the slack's VALUE means:
///
/// * [`RowInternMode::Exact`] – the slack *is* the requested form (up to
///   the integrality-preserving GCD canonicalization and the
///   function-preserving basic-variable substitution). An integer-valued
///   requested form makes the slack integer-valued, so Gomory cuts and
///   branch-and-bound may treat it as an integer variable.
/// * [`RowInternMode::Rescaled`] – the requested form did not fit
///   `Rational64` in any orientation, and the slack is defined as
///   `form / λ` for a positive width factor `λ` ([the wide-LP rescale]
///   [`Simplex::scale_big_to_narrow`]). Dividing an integer-valued form
///   by `λ` does NOT stay integer-valued in general (`3·2^62 + 1` scaled
///   by `1/52` takes value `1/52`), so integrality transfers ONLY when
///   the rescaled row is itself an integral form – the caller must check
///   the actual row before integer-marking the slack. Treating such a
///   slack as integer let a Gomory cut fabricate `52 | (1 - s_axiom)` –
///   a constraint implied by nothing – and refute a division axiom alone
///   (a false `unsat` on a `sat` QF_LIA goal; the arithmetic arc's
///   item 54).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RowInternMode {
    /// The slack is defined by the requested form (GCD-canonicalized,
    /// substituted): the same linear function.
    Exact,
    /// The slack is defined by the requested form divided by a positive
    /// width factor: the same zero-bound constraints, a DIFFERENT linear
    /// function whose integrality must be re-derived from the row.
    Rescaled,
}

/// A linear expression: sum of (coefficient, variable) pairs + constant
#[derive(Debug, Clone, Default, PartialEq)]
pub struct LinExpr {
    /// Terms: (variable, coefficient)
    pub terms: SmallVec<[(VarId, Rational64); 4]>,
    /// Constant term
    pub constant: Rational64,
}
impl LinExpr {
    /// Create a new linear expression
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    /// Create a constant expression
    #[must_use]
    pub fn constant(c: Rational64) -> Self {
        Self {
            terms: SmallVec::new(),
            constant: c,
        }
    }
    /// Create a variable expression
    #[must_use]
    pub fn var(v: VarId) -> Self {
        Self {
            terms: smallvec::smallvec![(v, Rational64::one())],
            constant: Rational64::zero(),
        }
    }
    /// Add a term
    pub fn add_term(&mut self, var: VarId, coef: Rational64) {
        if !coef.is_zero() {
            for (v, c) in &mut self.terms {
                if *v == var {
                    *c += coef;
                    if c.is_zero() {
                        self.terms.retain(|(v, _)| *v != var);
                    }
                    return;
                }
            }
            self.terms.push((var, coef));
        }
    }
    /// Add a constant
    pub fn add_constant(&mut self, c: Rational64) {
        self.constant += c;
    }

    /// The row a sequence of [`Self::add_term`] calls builds from `terms`
    /// over `constant`: duplicates merged, zero coefficients dropped.  The
    /// terms are appended directly when their variables are pairwise
    /// distinct and no coefficient is zero – the one case in which those
    /// scans leave every term untouched – and a short list is not worth the
    /// check.  `add_term` searches the row for every arriving term, so a
    /// wide row of distinct variables (a cardinality sum, a flow-conservation
    /// row) was quadratic in the scans, at every site that builds a row from
    /// its terms (issue #80).
    pub(crate) fn from_terms(terms: Vec<(VarId, Rational64)>, constant: Rational64) -> LinExpr {
        let direct = if terms.len() < 16 {
            false
        } else {
            let mut seen: FxHashSet<VarId> = FxHashSet::default();
            terms
                .iter()
                .all(|&(var, coef)| !coef.is_zero() && seen.insert(var))
        };
        if direct {
            return LinExpr {
                terms: terms.into_iter().collect(),
                constant,
            };
        }
        let mut expr = LinExpr::constant(constant);
        for (var, coef) in terms {
            expr.add_term(var, coef);
        }
        expr
    }
    /// Overflow-checked variant of [`Self::add_term`]: merges `coef` into
    /// the existing coefficient of `var` (or inserts a new term) exactly
    /// like `add_term`, but via `i64`-checked rational addition. Returns
    /// `false` (leaving `self` unmodified) if the merged coefficient would
    /// not fit back into a `Rational64`, instead of silently wrapping.
    #[must_use]
    /// Fused `+= f·coef` for one term: avoids materialising `f·coef` as a
    /// reduced intermediate before adding it to the (possibly absent) existing
    /// entry.  On integral tableaus (fresh LIA rows) this is plain `i64`
    /// multiply-add with zero gcds.
    fn try_add_term_mul(&mut self, var: VarId, f: Rational64, coef: Rational64) -> bool {
        if coef.is_zero() {
            return true;
        }
        for (v, c) in &mut self.terms {
            if *v == var {
                let Some(sum) = checked_mul_add_r64(*c, f, coef) else {
                    return false;
                };
                *c = sum;
                if c.is_zero() {
                    self.terms.retain(|(v, _)| *v != var);
                }
                return true;
            }
        }
        // Term absent: just f·coef.
        let Some(prod) = checked_mul_r64(f, coef) else {
            return false;
        };
        self.terms.push((var, prod));
        true
    }

    fn try_add_term(&mut self, var: VarId, coef: Rational64) -> bool {
        if coef.is_zero() {
            return true;
        }
        for (v, c) in &mut self.terms {
            if *v == var {
                let Some(sum) = checked_add_r64(*c, coef) else {
                    return false;
                };
                *c = sum;
                if c.is_zero() {
                    self.terms.retain(|(v, _)| *v != var);
                }
                return true;
            }
        }
        self.terms.push((var, coef));
        true
    }
    /// Negate the expression
    pub fn negate(&mut self) {
        for (_, c) in &mut self.terms {
            *c = -*c;
        }
        self.constant = -self.constant;
    }
    /// Multiply by a constant
    pub fn scale(&mut self, factor: Rational64) {
        for (_, c) in &mut self.terms {
            *c *= factor;
        }
        self.constant *= factor;
    }
    /// Check if this expression subsumes another (i.e., this is weaker or equal)
    ///
    /// For example, x + y <= 10 subsumes x + y <= 5 (the latter is stronger)
    /// Returns true if adding the other constraint is redundant given this one
    #[must_use]
    pub fn subsumes(&self, other: &LinExpr, self_is_le: bool, other_is_le: bool) -> bool {
        if self.terms.len() != other.terms.len() {
            return false;
        }
        for (i, (v1, c1)) in self.terms.iter().enumerate() {
            if let Some((v2, c2)) = other.terms.get(i) {
                if v1 != v2 || c1 != c2 {
                    return false;
                }
            } else {
                return false;
            }
        }
        match (self_is_le, other_is_le) {
            (true, true) => self.constant >= other.constant,
            (false, false) => self.constant <= other.constant,
            _ => false,
        }
    }
}

/// Width budget for fraction-free row arithmetic ([`IntRow`]): every
/// numerator and the shared denominator stays `≤ 2^62`.  The margin over
/// `i64::MAX` (2^63) is deliberate – the pivot substitution forms products
/// `d_e·n_v + n_e·m_v` and `d_r·d_e` in `i128`, and two 2^62 operands keep
/// every product ≤ 2^124 and every sum ≤ 2^125, comfortably inside `i128`
/// with NO checked-multiplication bailout on the hot path.
const INT_ROW_BUDGET: u128 = 1 << 62;

/// A tableau row in fraction-free (common-denominator) form:
/// `x_B = (Σ nᵢ·vᵢ + n_c) / D` with `D > 0` and every `|nᵢ|, n_c, D ≤
/// 2^62`.  This is the Bareiss-style representation the pivot substitution
/// runs on: the per-term rational `x + f·y` (three-plus gcds per term) is
/// replaced by integer multiply-subtract on the numerators plus ONE
/// row-level gcd chain – the substitution mass of a pivot drops from
/// ~3.5 gcds/term to ~1 (the single reduction back to the canonical
/// per-term `Rational64` row).
///
/// Value-identical to the canonical `LinExpr` it mirrors: every per-term
/// rational `nᵢ/D` reduced to lowest terms is exactly the stored canonical
/// coefficient.  The form itself stays JOINT-canonical (`gcd(all nᵢ, n_c,
/// D) = 1` after the reduction pass), which for exact rows coincides with
/// the minimal common denominator `lcm(term denominators)`: any prime power
/// of `D` absent from every term's reduced denominator would divide every
/// numerator, contradicting joint-canonicity.
///
/// In the integer tableau, an `IntRow` IS the tableau row's primary
/// form ([`TableRow::Int`]) – the canonical `LinExpr` materializes from it
/// lazily ([`materialize_lin`]), so the two can never disagree.
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct IntRow {
    /// Terms: (variable, integer numerator)
    terms: SmallVec<[(VarId, i128); 4]>,
    /// Constant numerator
    const_num: i128,
    /// Shared (positive) denominator
    denom: i64,
}

impl IntRow {
    /// The row's numerator of `var` (`None` when absent – absent terms are
    /// zero by convention and zero terms never exist in a canonical row).
    fn numerator_of(&self, var: VarId) -> Option<i128> {
        self.terms.iter().find(|(v, _)| *v == var).map(|(_, n)| *n)
    }

    /// Whether `v` appears as a term.
    fn contains(&self, v: VarId) -> bool {
        self.terms.iter().any(|(tv, _)| *tv == v)
    }
}

/// One tableau row in one of its two equivalent forms – the INTEGER
/// TABLEAU's storage (the integer-tableau design's Phase 1,
/// `2026-09-21-integer-tableau-design.md`):
///
/// * [`TableRow::Int`] – the fraction-free form a pivot's substitution
///   produced (integer numerators + shared denominator, within
///   [`INT_ROW_BUDGET`]).  The canonical rational row has NOT been
///   materialized: the per-term `checked_ratio_i128` write-back (one
///   gcd per term – the measured dominant arithmetic cost on the churn
///   probes) is deferred to the first consumer that actually reads
///   coefficients, through [`Simplex::row_lin`].
/// * [`TableRow::Lin`] – the canonical rational row, materialized (or
///   interned directly – the parse/intern path always produces this
///   form).
///
/// The two forms are VALUE-IDENTICAL (`substitute_row_ff`'s equivalence
/// grid pins the correspondence: the `IntRow` is the canonical row with
/// a common denominator, the canonical row is the `IntRow` reduced
/// per-term).  Materialization is a pure function of the content – laziness
/// changes WHEN a row is canonical, never WHAT it is, so every consumer
/// sees exactly the historical rows and the search trajectory is
/// bit-identical.  Var-SET readers (the column-diff maintenance, the
/// debug column verifier) may read either form's term lists directly –
/// the two forms name exactly the same variables (an integer numerator
/// is zero exactly when the canonical coefficient is).
#[derive(Debug, Clone)]
enum TableRow {
    /// Canonical rational row; the fraction-free form is buildable but
    /// unbuilt (the next pivot's substitution attempt builds it once).
    Lin(Arc<LinExpr>),
    /// Canonical rational row whose content has NO fraction-free form
    /// within [`INT_ROW_BUDGET`] (the negative marker – the build was
    /// attempted at commit and declined).  Prevents a per-pivot rebuild
    /// on the over-budget tail.
    LinNoInt(Arc<LinExpr>),
    /// Fraction-free form; canonical pending first coefficient access.
    Int(Arc<IntRow>),
}

impl TableRow {
    /// The row's canonical form (materializing `Int` on the fly, no
    /// memoization – for callers that already hold `&self`).
    fn lin_owned(&self) -> LinExpr {
        match self {
            TableRow::Lin(row) | TableRow::LinNoInt(row) => row.as_ref().clone(),
            TableRow::Int(int_row) => materialize_lin(int_row),
        }
    }
    /// The row's term VARIABLES (no coefficients) – form-independent
    /// (zero numerators never exist in any form's term list).
    fn term_vars(&self) -> SmallVec<[VarId; 4]> {
        match self {
            TableRow::Lin(row) | TableRow::LinNoInt(row) => {
                row.terms.iter().map(|(v, _)| *v).collect()
            }
            TableRow::Int(row) => row.terms.iter().map(|(v, _)| *v).collect(),
        }
    }
    /// Whether any term variable satisfies `pred` (no list built).
    fn any_var(&self, pred: &impl Fn(VarId) -> bool) -> bool {
        match self {
            TableRow::Lin(row) | TableRow::LinNoInt(row) => row.terms.iter().any(|(v, _)| pred(*v)),
            TableRow::Int(row) => row.terms.iter().any(|(v, _)| pred(*v)),
        }
    }
    /// Number of terms – exactly `term_vars().len()` without building it.
    fn terms_len(&self) -> usize {
        match self {
            TableRow::Lin(row) | TableRow::LinNoInt(row) => row.terms.len(),
            TableRow::Int(row) => row.terms.len(),
        }
    }
}

/// Fraction-free encoding of a canonical row: common denominator =
/// `lcm(denominators)` (chain of gcds), numerators scaled accordingly.
/// `None` when the result would leave the [`INT_ROW_BUDGET`] width (the
/// honest give-up – the caller keeps the per-term rational path for that
/// row; over-budget rows are the genuine determinant-ratio tail).
fn int_row_from_lin(row: &LinExpr) -> Option<IntRow> {
    // A denominator of 1 leaves the chain lcm unchanged; skipping it keeps
    // an all-integer row free of gcds (the integral cells regressed on the
    // per-term chain before the skip).
    let mut d: i128 = 1;
    for (_, c) in &row.terms {
        if *c.denom() != 1 {
            d = lcm_i128(d, *c.denom() as i128)?;
        }
    }
    if *row.constant.denom() != 1 {
        d = lcm_i128(d, *row.constant.denom() as i128)?;
    }
    if d > INT_ROW_BUDGET as i128 {
        return None;
    }
    let scaled = |c: &Rational64| -> Option<i128> {
        // d is the chain lcm, so the division is exact.
        let n = (*c.numer() as i128).checked_mul(d / *c.denom() as i128)?;
        (n.unsigned_abs() <= INT_ROW_BUDGET).then_some(n)
    };
    let mut terms: SmallVec<[(VarId, i128); 4]> = SmallVec::with_capacity(row.terms.len());
    for (v, c) in &row.terms {
        terms.push((*v, scaled(c)?));
    }
    Some(IntRow {
        terms,
        const_num: scaled(&row.constant)?,
        denom: d as i64,
    })
}

/// Whether [`int_row_from_lin`] would succeed on `row` – the same chain
/// of lcm's and the same budget test, deciding without building the row.
/// The commit sites of [`Simplex::pivot`] ask only this question (which
/// tag the committed row takes, `Lin` or `LinNoInt`), and building a row
/// to look at its `Option` was a `SmallVec` allocation and a gcd per term
/// per updated row per pivot: 58 % of a chain `x_0 < x_1 < … < x_n`, all
/// of it on rows whose integer form nothing read (issue #73).
fn lin_int_form_fits(row: &LinExpr) -> bool {
    if !lin_has_fraction(row) {
        // Every denominator is 1: the common denominator is 1 and the
        // numerators are the coefficients, so only their magnitudes are
        // left to check (issue #73 – the chain's rows are all of this kind).
        return row
            .terms
            .iter()
            .all(|(_, c)| fits_budget(*c.numer() as i128))
            && fits_budget(*row.constant.numer() as i128);
    }
    let mut d: i128 = 1;
    for (_, c) in &row.terms {
        if *c.denom() == 1 {
            continue;
        }
        d = match lcm_i128(d, *c.denom() as i128) {
            Some(d) => d,
            None => return false,
        };
    }
    if *row.constant.denom() != 1 {
        d = match lcm_i128(d, *row.constant.denom() as i128) {
            Some(d) => d,
            None => return false,
        };
    }
    if d > INT_ROW_BUDGET as i128 {
        return false;
    }
    let scaled = |c: &Rational64| -> bool {
        // d is the chain lcm, so the division is exact.
        match (*c.numer() as i128).checked_mul(d / *c.denom() as i128) {
            Some(n) => n.unsigned_abs() <= INT_ROW_BUDGET,
            None => false,
        }
    };
    row.terms.iter().all(|(_, c)| scaled(c)) && scaled(&row.constant)
}

/// `|v| ≤ `[`INT_ROW_BUDGET`]: the one test a numerator with denominator 1
/// needs to scale into the fraction-free form.
fn fits_budget(v: i128) -> bool {
    v.unsigned_abs() <= INT_ROW_BUDGET
}

/// Whether any coefficient or the constant of `row` is a fraction.  An
/// all-integer row has the common denominator 1, so the pivot's
/// fraction-free gate (`denom > 1` on either side) is decided by this scan
/// before any row is built.
fn lin_has_fraction(row: &LinExpr) -> bool {
    *row.constant.denom() != 1 || row.terms.iter().any(|(_, c)| *c.denom() != 1)
}

/// Materialize a fraction-free row's CANONICAL form: per-term
/// `checked_ratio_i128` over the shared denominator (one gcd per term),
/// zero numerators dropped (they never exist in a well-formed `IntRow`,
/// but the writer is defensive).  This is byte-for-byte the write-back
/// `substitute_row_ff` performs – factored out so the lazy path produces
/// exactly what the eager path did (the equivalence grid pins the
/// correspondence).
fn materialize_lin(row: &IntRow) -> LinExpr {
    // Infallible BY THE BUDGET INVARIANT: every |numerator| and the
    // denominator of a tableau-admitted `IntRow` are <= 2^62
    // (`INT_ROW_BUDGET`, checked at every construction site), so after
    // dividing out the gcd both parts still fit `i64` with a bit to
    // spare – the casts below cannot wrap.  (The debug_asserts pin the
    // invariant; a violation is a constructor bug, never a runtime
    // guess.)
    let d = row.denom as i128;
    debug_assert!(d > 0 && d <= INT_ROW_BUDGET as i128);
    debug_assert!(
        row.terms
            .iter()
            .all(|(_, n)| n.unsigned_abs() <= INT_ROW_BUDGET)
    );
    debug_assert!(row.const_num.unsigned_abs() <= INT_ROW_BUDGET);
    let mk = |n: i128| -> Rational64 {
        let g = gcd_i128(n, d);
        let g = if g == 0 { 1 } else { g };
        let (nn, dd) = (n / g, d / g);
        debug_assert!(nn.unsigned_abs() <= i64::MAX as u128 && (dd as u128) <= i64::MAX as u128);
        Rational64::new_raw(nn as i64, dd as i64)
    };
    let mut out = LinExpr::new();
    out.constant = mk(row.const_num);
    out.terms.reserve(row.terms.len());
    for (v, n) in &row.terms {
        let c = mk(*n);
        if !c.is_zero() {
            out.terms.push((*v, c));
        }
    }
    out
}

/// The entering row's exact (`BigRational`) form, from whichever
/// entering form exists (canonical, born-integer, or the wide form
/// itself) – the lazy `entering_big_cell`'s builder (the cold-tail
/// consumers only).
fn entering_big_from(lin: &Option<LinExpr>, born: &Option<IntRow>) -> BigLinExpr {
    if let Some(w) = born {
        let d = w.denom as i128;
        BigLinExpr {
            terms: w
                .terms
                .iter()
                .map(|(v, n)| {
                    (
                        *v,
                        num_rational::BigRational::new(
                            num_bigint::BigInt::from(*n),
                            num_bigint::BigInt::from(d),
                        ),
                    )
                })
                .collect(),
            constant: num_rational::BigRational::new(
                num_bigint::BigInt::from(w.const_num),
                num_bigint::BigInt::from(d),
            ),
        }
    } else if let Some(e) = lin {
        BigLinExpr {
            terms: e.terms.iter().map(|(v, c)| (*v, big_r64(c))).collect(),
            constant: big_r64(&e.constant),
        }
    } else {
        // The wide entering form populates the cell directly; this arm is
        // unreachable with an empty cell.
        BigLinExpr::default()
    }
}

/// The entering variable's solved row, BORN in its integer form from an
/// integer-form leaving row (Phase 3 of the integer tableau): solving
/// `b = (Σ nᵢvᵢ + n_c)/D` for the entering variable (`n_e` its numerator)
/// gives `e = (D·b − Σ_{i≠e} nᵢvᵢ − n_c)/n_e` – re-denomination only
/// sign-flips budget-bounded numerators, so the result is EXACT AND
/// NARROW BY CONSTRUCTION (no intermediate can overflow; the historical
/// `build_pivot_expr` exact/wide retries are unreachable for an `Int`
/// leaving row) and admitted by construction (`|N| ≤ 2^62`,
/// `denominator = |n_e| ≤ 2^62`).
///
/// Term order matches `build_pivot_expr` exactly – `basic_var` first,
/// then the leaving row's terms in order – so downstream iteration,
/// column maintenance and content addressing see the same shape.
fn born_entering_row(leaving: &IntRow, n_e: i128, basic_var: VarId, nonbasic_var: VarId) -> IntRow {
    debug_assert!(n_e != 0, "entering coefficient is nonzero");
    let d = leaving.denom as i128;
    let s: i128 = if n_e < 0 { -1 } else { 1 };
    let mut terms: SmallVec<[(VarId, i128); 4]> = SmallVec::with_capacity(leaving.terms.len());
    terms.push((basic_var, s * d));
    for (v, n) in &leaving.terms {
        if *v != nonbasic_var {
            let num = -s * n;
            debug_assert!(num != 0, "leaving terms are zero-free");
            terms.push((*v, num));
        }
    }
    let denom = s * n_e;
    debug_assert!(denom > 0 && denom <= INT_ROW_BUDGET as i128);
    IntRow {
        terms,
        const_num: -s * leaving.const_num,
        denom: denom as i64,
    }
}

/// Exact `lcm` on `i128` inputs, `None` on overflow.
fn lcm_i128(a: i128, b: i128) -> Option<i128> {
    debug_assert!(a > 0 && b > 0, "denominators are positive");
    let g = gcd_i128(a, b);
    (a / g).checked_mul(b)
}

/// The fraction-free pivot substitution, semantically identical to
/// [`Simplex::substitute_row_fast`] (and bit-identical in output – same
/// canonical coefficients, same term ORDER, same zero-term dropping),
/// computed on [`IntRow`] encodings:
///
/// * `row` is the substituted tableau row (`(nᵢ, D_r)`), `n_e` its
///   numerator of the entering variable,
/// * `entering` is the entering variable's solved row (`(mⱼ, D_e)`),
///
/// result numerators `N_v = D_e·n_v + n_e·m_v` over the shared denominator
/// `D_r·D_e`, then one joint gcd-reduction pass.  Every operand is within
/// [`INT_ROW_BUDGET`], so the `i128` products cannot overflow and the only
/// `None` is a final that does not fit a canonical `Rational64` – exactly
/// the case where `substitute_row_fast` also declines, so the caller's
/// exact-`BigRational` retry produces the same row this function could not.
///
/// Returns the canonical row plus its fraction-free re-encoding when that
/// stays within budget (`None` encoding = keep it out of the cache; the
/// per-term row may still fit `Rational64` fine).
fn substitute_row_ff(
    row: &IntRow,
    n_e: i128,
    entering: &IntRow,
    nonbasic_var: VarId,
) -> Option<IntRow> {
    let d_r = row.denom as i128;
    let d_e = entering.denom as i128;
    // Budget invariants (structural: entries only come from budget-checked
    // builders) – every product below is ≤ 2^124 and every sum ≤ 2^125,
    // inside `i128` without checked arithmetic on the hot path.
    debug_assert!(n_e != 0, "entering coefficient is nonzero");
    debug_assert!(
        d_r > 0 && d_e > 0 && d_r <= INT_ROW_BUDGET as i128 && d_e <= INT_ROW_BUDGET as i128
    );
    debug_assert!(
        row.terms
            .iter()
            .all(|(_, n)| n.unsigned_abs() <= INT_ROW_BUDGET)
    );
    debug_assert!(
        entering
            .terms
            .iter()
            .all(|(_, n)| n.unsigned_abs() <= INT_ROW_BUDGET)
    );
    // Union merge in the exact order `substitute_row_fast` produces:
    // row terms first (minus the entering term), then entering terms
    // absent from the row – cancellation to zero drops a row term in
    // place; an appended term is never zero (`n_e ≠ 0`, `m_v ≠ 0`).
    let mut nums: SmallVec<[(VarId, i128); 4]> = SmallVec::with_capacity(row.terms.len());
    for (v, n_v) in &row.terms {
        if *v == nonbasic_var {
            continue;
        }
        let m_v = entering.numerator_of(*v).unwrap_or(0);
        let n = d_e * n_v + n_e * m_v;
        if n != 0 {
            nums.push((*v, n));
        }
    }
    for (v, m_v) in &entering.terms {
        if !row.contains(*v) {
            // The entering row references the leaving basic (its first
            // term) – always an append, like every absent variable.
            let n = n_e * m_v;
            debug_assert!(n != 0, "appended terms carry nonzero entering numerators");
            if n != 0 {
                nums.push((*v, n));
            }
        }
    }
    let mut const_num = d_e * row.const_num + n_e * entering.const_num;
    let mut d = d_r * d_e;
    debug_assert!(d > 0, "denominators are positive, so their product is");
    // One joint reduction: gcd chain over (denominator, numerators,
    // constant) with early exit at 1.  After it, the form is
    // joint-canonical (see [`IntRow`]); unreduced large products come back
    // down to the row's minimal common denominator.
    //
    // DIVISION-FIRST STEP (the walk's measured shape): the accumulated `g`
    // stabilizes early and then divides every remaining numerator – on the
    // churn probe 93 % of chains never hit the early exit, and in the
    // `== g0` Bareiss class (31 % of full walks) NO numerator ever reduces
    // `g`.  So the per-step operation is Euclid's identity: for operands
    // inside `u64`, `gcd(g, n) = n % g == 0 ? g : gcd(g, n % g)` – the
    // dominant "already divides" case costs one branch-free hardware
    // division (a mask when `g` is a power of two) instead of a binary-gcd
    // call, and the residue path runs the kernel on a pair `< g`.  The
    // identity is exact, so the walk's `g` equals the naive chain's at
    // every step: BIT-IDENTICAL output.
    let mut g = gcd_i128(d, const_num);
    if g > 1 {
        for (_, n) in &nums {
            let an = n.unsigned_abs();
            if g <= u64::MAX as i128 && an <= u64::MAX as u128 {
                let r = (an as u64) % (g as u64);
                if r == 0 {
                    continue; // g already divides n
                }
                g = gcd_u64(g as u64, r) as i128;
            } else {
                g = gcd_i128(g, *n);
            }
            if g == 1 {
                break;
            }
        }
    }
    if g > 1 {
        d /= g;
        for (_, n) in &mut nums {
            *n /= g;
        }
        const_num /= g;
    }
    // No canonical write-back: the row COMMITS in its integer form and
    // `materialize_lin` produces the canonical row lazily on the first
    // coefficient read (the integer-tableau bridge).  Admission is the
    // same budget the write-back's `checked_ratio_i128` calls enforced –
    // and a budget-admitted row ALWAYS narrows (|N|, D <= 2^62 implies
    // the reduced parts fit i64), so the write-back could never decline
    // where admission passed; dropping it changes nothing about which
    // rows take this path.
    let fits = d <= INT_ROW_BUDGET as i128
        && const_num.unsigned_abs() <= INT_ROW_BUDGET
        && nums.iter().all(|(_, n)| n.unsigned_abs() <= INT_ROW_BUDGET);
    if !fits {
        return None;
    }
    Some(IntRow {
        terms: nums,
        const_num,
        denom: d as i64,
    })
}

/// Canonical positive rescaling of a row's coefficients: multiply the whole
/// linear form by `lcm(denominators) / gcd(|numerators|)` so that every
/// coefficient becomes an integer and the coefficient set has GCD 1.
///
/// This is the Dutertre–de-Moura / Z3 `lar_solver` row normalization.  It is
/// the overflow defence for exact-rational pivoting: a row asserted with
/// large constants (e.g. every coefficient a multiple of 10⁹ – the scaled
/// `gap` family, `scale_log10`) enters the tableau as single-digit integers
/// instead, and the pivot products that would overflow `i64` at 10⁹·10¹⁰
/// magnitudes never form.  Pivots on genuinely coprime huge coefficients can
/// still overflow; those keep the existing honest-bail contract
/// ([`Simplex::pivot`] transactional checked arithmetic → `resource_limit` →
/// `Unknown`).
///
/// SOUND for every consumer of a row because the rescaling is by a strictly
/// POSITIVE rational:
/// * the constraint a row carries is the bound `slack ◦ 0` (`≤`/`≥`/`=`),
///   and `slack` is defined BY this row – scaling the row rescales the
///   slack's unit, which no bound outside the row references (all bounds set
///   by `add_le`/`add_ge`/`add_eq` are exactly `0`);
/// * strict (`δ`-encoded) bounds stay sound: values live in `ℚ[ε]` ordered
///   lexicographically, and a positive per-row rescaling of `δ` magnitudes
///   preserves satisfiability-equivalence with the strict real system by the
///   classical Dutertre–de-Moura / Cimatti et al. argument (evaluate a
///   `ℚ[ε]` model at a positive rational `ε₀` smaller than the reciprocal of
///   the largest `δ`-coefficient in the system);
/// * reason ids, conflict explanations (Farkas combinations close exactly
///   in whatever scale each row carries), propagation algebra, cuts (any
///   positive multiple of a valid cut is valid) and the model (term
///   variables are never row-scaled) are all scale-invariant or
///   per-row-consistent.
///
/// Transactional like [`Simplex::pivot`]: on any checked-arithmetic overflow
/// (an `lcm`/`gcd`/rescale that does not fit `i64`) the form is left
/// untouched and the caller proceeds with the raw expression.
///
/// Returns `true` when the form was already canonical (fast-path check for
/// callers that key caches on the canonical shape).
pub(crate) fn canonicalize_lin_form(
    terms: &mut [(VarId, Rational64)],
    constant: &mut Rational64,
) -> bool {
    if terms.is_empty() {
        return true;
    }
    // Fast path: all coefficients already canonical integers with gcd 1.
    let mut integral = true;
    for (_, c) in terms.iter() {
        if *c.denom() != 1 {
            integral = false;
            break;
        }
    }
    if integral {
        let mut g: i64 = 0;
        for (_, c) in terms.iter() {
            let Some(abs_n) = c.numer().checked_abs() else {
                return false;
            };
            g = if g == 0 { abs_n } else { gcd_i64(g, abs_n) };
        }
        if g == 1 {
            return true;
        }
    }
    // L = lcm of the denominators (checked).
    let mut l: i64 = 1;
    for (_, c) in terms.iter() {
        let d = *c.denom();
        let gd = gcd_i64(l, d);
        if gd == 0 {
            return false;
        }
        let Some(quot) = d.checked_div(gd) else {
            return false;
        };
        let Some(next) = l.checked_mul(quot) else {
            return false;
        };
        l = next;
    }
    // N = gcd of the |numerators| scaled onto the common denominator L.
    let mut n_gcd: i64 = 0;
    for (_, c) in terms.iter() {
        let (n, d) = (*c.numer(), *c.denom());
        let Some(n_abs) = n.checked_abs() else {
            return false;
        };
        let Some(factor) = l.checked_div(d) else {
            return false;
        };
        let Some(scaled) = n_abs.checked_mul(factor) else {
            return false;
        };
        n_gcd = if n_gcd == 0 {
            scaled
        } else {
            gcd_i64(n_gcd, scaled)
        };
    }
    if n_gcd == 0 {
        // All coefficients zero (callers drop those, but stay total).
        return false;
    }
    let scale = Rational64::new(l, n_gcd);
    // Dry-run every rescale (the constant is not exact by construction; the
    // coefficient products are, but go through the same checked path) and
    // only then commit – the function is transactional.
    let mut rescaled: Vec<Rational64> = Vec::with_capacity(terms.len());
    for (_, c) in terms.iter() {
        let Some(s) = checked_mul_r64(*c, scale) else {
            return false;
        };
        rescaled.push(s);
    }
    let Some(new_constant) = checked_mul_r64(*constant, scale) else {
        return false;
    };
    for (i, (_, c)) in terms.iter_mut().enumerate() {
        *c = rescaled[i];
    }
    *constant = new_constant;
    true
}
/// Which bound the LEAVING variable of a pivot is snapped to when it exits
/// the basis.  The snap target is part of each driver's pivot SEMANTICS, not
/// a free choice: the standard feasibility repair drives the violated basic
/// back to the bound it violated (Dutertre–de Moura CAV'06) – snapping
/// anywhere else overshoots the repair by the whole bound interval, and the
/// overshoot lands on the entering variable through the row equation,
/// manufacturing a fresh violation of the same size.  On bound sets with
/// many two-sided pins (the propagation-enriched states), two mirrored rows
/// then swap basis positions forever: the `wisas_xs_8_13` livelock, 100k
/// pivots to a budget exhaustion that degraded a z3-certified `unsat` to
/// `unknown`.  The SOI driver instead snaps the blocking basic to the bound
/// its RATIO TEST identified (the rate's direction), which may differ from
/// the violated one; the optimizer snaps per its own ratio test.  Drivers
/// with no violation context (initialization-shaped pivots) keep the
/// historical lower-preferred rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SnapBound {
    /// Drive/snap the leaving variable to its lower bound.
    Lower,
    /// Drive/snap the leaving variable to its upper bound.
    Upper,
    /// No driver context: lower bound when one exists, else upper (the
    /// historical rule).
    LowerPreferred,
}

impl SnapBound {
    /// The bound a violated `bound`'s repair drives its variable to.
    #[must_use]
    pub(crate) fn from_violated(kind: BoundType) -> Self {
        match kind {
            BoundType::Lower | BoundType::Equal => SnapBound::Lower,
            BoundType::Upper => SnapBound::Upper,
            BoundType::None => SnapBound::LowerPreferred,
        }
    }
}

/// Bound type
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundType {
    /// No bound
    None,
    /// Lower bound (x >= b)
    Lower,
    /// Upper bound (x <= b)
    Upper,
    /// Equality (x = b)
    Equal,
}
/// A bound on a variable
#[derive(Debug, Clone, PartialEq)]
pub struct Bound {
    /// Bound type
    pub kind: BoundType,
    /// Bound value (supports strict bounds via delta; exact wide values
    /// through [`BoundValue::Wide`])
    pub value: BoundValue,
    /// Primary reason (assertion that caused this bound).
    pub reason: u32,
    /// Additional contributing reasons beyond `reason`. Populated when this
    /// bound was *derived* by propagation from several non-basic-variable
    /// bounds (see [`Simplex::propagate_bounds`] / [`Simplex::tighten_bounds`]):
    /// such a derived bound is implied by ALL of the bounds that fed the
    /// derivation, not just one. Conflict explanations
    /// ([`Simplex::explain_conflict`] and the bound-crossing check in
    /// [`Simplex::check`]) must emit `reason` together with every entry here,
    /// otherwise the Farkas/conflict clause is incomplete -- an unsound
    /// explanation that omits genuine antecedents.
    pub aux_reasons: SmallVec<[u32; 4]>,
}
impl Bound {
    /// Iterate over every reason (primary + auxiliary) backing this bound.
    pub(super) fn all_reasons(&self) -> impl Iterator<Item = u32> + '_ {
        core::iter::once(self.reason).chain(self.aux_reasons.iter().copied())
    }
}
/// A propagated bound derived from constraint analysis
#[derive(Debug, Clone)]
pub struct PropagatedBound {
    /// The variable that got a new bound
    pub var: VarId,
    /// Whether it's a lower bound (true) or upper bound (false)
    pub is_lower: bool,
    /// The bound value (exact when the derivation's value leaves width –
    /// see [`BoundValue`])
    pub value: BoundValue,
    /// The reasons (assertion IDs) that imply this bound
    pub reasons: SmallVec<[u32; 4]>,
}
/// An undo entry for reverting a bound change
#[derive(Debug, Clone)]
enum BoundUndo {
    /// Lower bound was None, now has a value
    LowerWasNone(VarId),
    /// Lower bound was Some, save old value
    LowerWasSome(VarId, Bound),
    /// Upper bound was None, now has a value
    UpperWasNone(VarId),
    /// Upper bound was Some, save old value
    UpperWasSome(VarId, Bound),
}
/// One infeasibility for the SOI driver: a basic variable violating one of
/// its bounds.  `sigma` is +1 when below the lower bound (must increase)
/// and -1 when above the upper bound (must decrease); `target` is the
/// violated bound's value.
#[derive(Clone, Copy)]
pub(crate) struct SoiError {
    var: VarId,
    sigma: i8,
    target: DeltaRational,
}

/// The slice-6 pass's two mutable destinations (see `propagate_bounds_in`):
/// the store queue and the pending crossing.
#[derive(Default)]
pub(crate) struct Slice6Out {
    propagated: Vec<PropagatedBound>,
    pending: Option<Vec<u32>>,
}

/// Simplex tableau state
#[derive(Debug)]
pub struct Simplex {
    /// A bound-crossing conflict (lower > upper on one variable) recorded by
    /// the most recent bound assertion that completed the crossing pair, not
    /// yet consumed by a probe (see [`Self::bound_crossing_conflict`]).
    /// `None` when no crossing is pending.
    ///
    /// This is what makes the probe O(1): the crossing can only appear at
    /// the moment the SECOND bound of the pair is set (assignments shift,
    /// bounds do not), so recording it there – with both bounds' full reason
    /// antecedents – turns the literal-time probe from an O(variables) scan
    /// into a take.  Cleared on `pop`: a backtrack removes the asserting
    /// literal, and reporting a conflict whose bounds no longer hold would
    /// blame literals that are no longer assigned.
    pending_crossing: Option<Vec<u32>>,
    /// Per-variable BOUND version: bumped by every bound write (store or
    /// undo restore) to `var`, so [`Self::propagate_bounds_in`] can skip
    /// re-deriving rows none of whose variables moved.  A derivation is a
    /// pure function of its row's contents and the bounds of the variables
    /// it references (basic included) – unchanged versions guarantee the
    /// same derivations, and the last derivation at a version already
    /// stored everything it could tighten.
    bound_ver: Vec<u64>,
    /// Touched-row set for the row-driven atom propagation (z3
    /// `touched_rows`): basics whose rows reference a variable whose bound
    /// changed since the propagation last drained the set. Tracked only
    /// while `aprop_track` (the `NIXIE_APROP_ROW` study arm) is on – an
    /// unarmed `note_bound_change` pays one `bool` test.
    aprop_track: bool,
    aprop_dirty_rows: Vec<VarId>,
    aprop_row_marked: Vec<bool>,
    /// Monotone structural epoch: bumped by every row insert/remove
    /// (intern, pivot, wide capture/migration/rescale, reset).  Rows are
    /// content-replaced, never edited in place (only the `columns` index
    /// mutates), so the insert/remove sites are the complete bump set.
    rows_ver: u64,
    /// Monotone crossing-export epoch: bumped whenever a pending crossing
    /// is consumed (`bound_crossing_conflict`) or cleared (`pop`).  The
    /// incremental skip must not suppress a crossing that would re-fire
    /// at unchanged inputs, so its consumption re-arms every row.
    cross_ver: u64,
    /// Slice-6 candidate bookkeeping (see `propagate_bounds_in`): rows a
    /// `bound_ver` bump marked (indexed by basic variable), the "every row
    /// is a candidate" flag (`reset`), and the global derivation inputs as
    /// last seen by a pass – a change in either makes the next pass visit all.
    s6_mark: Vec<bool>,
    s6_all: bool,
    s6_last_globals: Option<(u64, u64, usize)>,
    /// Whether any row has been marked since the previous pass consumed
    /// the marks.  The candidate scan walks the whole `tableau` to FIND the
    /// marked rows; with the global inputs unchanged and this clear there
    /// is none to find, and the walk is skipped (see `propagate_bounds_in`).
    /// Raised by `s6_mark_rows_of` when it marks a row – a bound change on
    /// a variable no row reads raises nothing, and the next pass skips.
    s6_any_marked: bool,
    /// This tableau's candidate-scan census (see [`S6ScanKind`]; the same
    /// counts as the process-wide [`S6_SCAN_TRACE`], per instance).
    s6_census: [u64; S6ScanKind::KindCount as usize],
    /// Number of original variables
    num_vars: usize,
    /// Number of slack variables
    num_slack: usize,
    /// Current assignment (using delta-rationals for strict bounds)
    assignment: Vec<DeltaRational>,
    /// Lower bounds
    lower: Vec<Option<Bound>>,
    /// Upper bounds
    upper: Vec<Option<Bound>>,
    /// Tableau rows: basic variable -> linear combination of non-basic.
    /// INTEGER-TABLEAU storage (Phase 1): a row lives in its fraction-free
    /// form ([`TableRow::Int`]) when a pivot just produced it – the
    /// canonical rational row materializes on the first coefficient read
    /// ([`Self::row_lin`]); intern-time rows enter already canonical
    /// ([`TableRow::Lin`]).  The two forms are value-identical (see
    /// [`TableRow`]); consumers see exactly the historical rows.
    tableau: FxHashMap<VarId, TableRow>,
    /// Rows whose exact substituted content does not fit `Rational64` –
    /// a coefficient or the constant leaves `i64` width and stays there.
    /// They keep their EXACT meaning (the slack equals the exact linear
    /// form) but are excluded from the narrow machinery: the tableau never
    /// pivots through them, propagation skips them (a missing
    /// `tableau.get` already reads as "absent" everywhere), and their
    /// values are re-derived exactly on every assignment update.  A bound
    /// violation on a wide row is only detectable when the violated VALUE
    /// itself fits (`Rational64` bounds against an exactly-evaluated
    /// value); otherwise the honest `resource_limit` applies.  This is the
    /// wide-LP wall's remaining territory made sound and partial: no
    /// wrapped verdicts, decided wherever representability allows.
    wide_rows: FxHashMap<VarId, BigLinExpr>,
    /// Exact POINT values of variables (basic or non-basic) whose current
    /// assignment does not fit `Rational64` width – the point-value
    /// counterpart of `wide_rows`: a non-basic snapped to a wide bound
    /// (branch bounds at `2^63`), or a pivot snap whose target is wide.
    /// `assignment[i]` then holds a stale representative while THIS map
    /// holds the honest value; exact readers (`delta_value_exact`,
    /// `eval_big_raw`, `update_row_exact`) consult it first, narrow
    /// consumers defer through the staleness flag as they already do for
    /// wide basics.  Cleared whenever a narrow value is assigned to the
    /// variable, and on `reset` (points are re-derived like assignments,
    /// not trailed).
    wide_points: FxHashMap<VarId, BigDeltaRational>,
    /// A bounded wide row's value was unrepresentable (or stale-ref'd) at
    /// the last assignment pass: mid-search this is TRANSIENT (the search
    /// may move to a point where it narrows – often the value is exactly 0
    /// once the constraint holds), so it must not break the check; the
    /// convergence points (`check` after `make_feasible`, and
    /// `state_feasible`'s model-snapshot gate) re-classify the row exactly
    /// and only then decline.
    wide_pending: bool,
    /// Column index: non-basic variable -> basic variables whose rows
    /// reference it.  Lets a bound change on one variable update exactly the
    /// rows that depend on it (O(column)) instead of re-deriving the whole
    /// tableau (`update_assignment`, O(tableau·terms)) after every pop or
    /// bound assertion – the Dutertre–de Moura incremental-assignment
    /// maintenance structure.  Kept in lockstep with `tableau` by
    /// `intern_row` and `pivot`.
    columns: FxHashMap<VarId, Arc<SmallVec<[VarId; 4]>>>,
    /// Z3 `static_matrix` back-pointer discipline, adapted to nixie's
    /// immutable rows: `(var, row) -> index of row inside columns[var]`.
    /// Rows here are content-replaced `Arc` values with no in-place term
    /// cells, so the back-pointer lives in this side map instead of inside
    /// the row; a removal reads the slot, `swap_remove`s that position and
    /// fixes up exactly ONE moved entry's slot – O(1) instead of the linear
    /// `position` scan that dominated dense QF_LIA (39.6% of arctic
    /// matrix CPU in the 2026-11-10 scan).  A slot is only ever acted on
    /// after verifying `columns[var][slot] == row`; disagreement falls
    /// back to the authoritative scan, so a stale slot can slow a drop
    /// but never mis-remove.  The resulting vector contents (and hence
    /// every column iteration order) are identical to the scan-based
    /// removal by construction.
    column_slots: FxHashMap<(VarId, VarId), u32>,
    /// Content-addressed row identities: canonical linear form (over stable
    /// VarIds) -> the slack whose row defines it.  Every `add_*` constraint
    /// API routes through [`Self::intern_row_cached`], so repeated assertions
    /// of the same form – from either polarity of an atom, SAT re-sends, or
    /// scratch scopes like the entailed-equality probes – share ONE row and
    /// differ only in the (scoped, trailed) bounds they set on it.  Without
    /// this, every call allocated a permanent row, and the probe paths alone
    /// grew the tableau without bound.
    ///
    /// Entries are validated against the tableau on every lookup
    /// ([`Self::intern_row_cached`]): rows interned inside a decision scope
    /// are REMOVED by that scope's `pop` (see `row_scope_trail`), and a cache
    /// entry naming a removed row simply misses and re-interns.
    row_ids: FxHashMap<LinKey, VarId>,
    /// Content addressing for the WIDE store (`wide_rows`): identical
    /// exact rows intern once, mirroring [`Self::row_ids`] for the narrow
    /// tableau.  Rebuild rounds re-assert the same atoms; without this
    /// each round minted a duplicate wide row (item 91).
    wide_row_ids: FxHashMap<BigLinKey, VarId>,
    /// Rows (slack ids) interned inside the current decision scope, in
    /// insertion order; `pop` removes them (and, transitively, any surviving
    /// row that references them) from the tableau, mirroring the old
    /// `NewSlack` structural undo.  Unlike that undo, VarIds themselves are
    /// never recycled – only the ROWS die – so term interning, the parallel
    /// arrays and every cached VarId stay valid forever.
    row_scope_trail: Vec<VarId>,
    /// Marks into `row_scope_trail`, parallel to `trail_limits`.
    row_scope_marks: Vec<usize>,
    /// Basic variables
    basic: Vec<bool>,
    /// The narrow tableau's basics as a compact list – exactly the key set
    /// of `tableau` – with a dense position index for O(1) membership and
    /// swap-removal. `find_violating` walked `tableau.keys()` once per
    /// feasibility pivot (a hash-table scan over every bucket: 8 % of a
    /// wisa run) for a selection – the smallest violating id – that needs
    /// only the key set. Maintained at the four `tableau` membership sites.
    basic_list: Vec<VarId>,
    basic_pos: Vec<u32>,
    /// Infeasible basic variable (if any)
    infeasible: Option<VarId>,
    /// Pending propagated bounds
    propagated: Vec<PropagatedBound>,
    /// Trail of undo operations
    trail: Vec<BoundUndo>,
    /// Trail size at each decision level
    trail_limits: Vec<usize>,
    /// Cached assignments for warm-starting (basis caching)
    /// Saves assignment state at each decision level for faster incremental solving
    /// Lazily saved tableau snapshots for correct restoration on pop.
    /// Pivoting during `check()` modifies rows in-place, so the first operation
    /// that can mutate a scoped basis snapshots it.  A decision level that only
    /// accumulates trailed bounds/rows needs no full-tableau clone.
    /// Pivoting rule to use
    /// Maximum number of pivot operations before giving up
    max_pivots: usize,
    /// SOI feasibility driver enabled (see `SimplexConfig::enable_soi`).
    soi_enabled: bool,
    /// Set to `true` when the most recent `check()`/`dual_simplex()` aborted
    /// because it hit `max_pivots` without proving feasibility or infeasibility.
    ///
    /// When this flag is set, an `Ok(())` result from `check()` MUST NOT be
    /// interpreted as "satisfiable" – the LP state is unresolved (an incomplete
    /// resource-limited run), and callers deciding satisfiability have to report
    /// `Unknown` rather than `Sat`.  See [`Simplex::resource_limit_reached`].
    resource_limit: bool,
    /// Whether `assignment[]` is consistent with the current tableau+bounds
    /// (incrementally maintained on `add_le`/basic-bound changes).  When true,
    /// `check()` may skip the O(tableau) `crash_basis` re-derivation and go
    /// straight to `make_feasible`.  Conservatively cleared on non-basic bound
    /// changes and on `pop` (where restoring is cheaper than proving
    /// consistency).  Dutertre–de-Ma-style incremental assignment, adapted to
    /// nixie's slack-per-constraint tableau.
    assignment_current: bool,
    /// The delta-vs-reeval canary (item 85, wide-literal study): when set,
    /// every snap-delta propagation is checked against the exact evaluation
    /// of the substituted row and reconciled to it – the exact value wins.
    /// Opt-in because the re-evaluation is the cost the incremental path
    /// exists to avoid (the full per-pivot re-evaluation was 40–52% of
    /// QF_UFLIA runtime).
    delta_verify: bool,
}
impl Default for Simplex {
    fn default() -> Self {
        Self::new()
    }
}
impl Simplex {
    /// Create a new Simplex instance
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(SimplexConfig::default())
    }
    /// Create a new Simplex instance with custom configuration
    #[must_use]
    pub fn with_config(config: SimplexConfig) -> Self {
        Self {
            num_vars: 0,
            num_slack: 0,
            pending_crossing: None,
            bound_ver: Vec::new(),
            aprop_track: false,
            aprop_dirty_rows: Vec::new(),
            aprop_row_marked: Vec::new(),
            rows_ver: 0,
            cross_ver: 0,
            s6_mark: Vec::new(),
            s6_all: true,
            s6_last_globals: None,
            s6_any_marked: false,
            s6_census: [0; S6ScanKind::KindCount as usize],
            assignment: Vec::new(),
            lower: Vec::new(),
            upper: Vec::new(),
            tableau: FxHashMap::default(),
            wide_rows: FxHashMap::default(),
            wide_points: FxHashMap::default(),
            wide_pending: false,
            columns: FxHashMap::default(),
            column_slots: FxHashMap::default(),
            row_ids: FxHashMap::default(),
            wide_row_ids: FxHashMap::default(),
            row_scope_trail: Vec::new(),
            row_scope_marks: vec![0],
            basic: Vec::new(),
            basic_list: Vec::new(),
            basic_pos: Vec::new(),
            infeasible: None,
            propagated: Vec::new(),
            trail: Vec::new(),
            trail_limits: vec![0],
            max_pivots: config.max_pivots,
            // Experiment knob (NIXIE_ARITH_SOI=1) mirroring the
            // NIXIE_SAT_VMTF_FOCUS precedent: lets the A/B measurement run
            // without CLI plumbing while the flag default stays off.
            #[cfg(feature = "std")]
            soi_enabled: config.enable_soi
                || crate::env::get("NIXIE_ARITH_SOI").as_deref() == Ok("1"),
            #[cfg(not(feature = "std"))]
            soi_enabled: config.enable_soi,
            resource_limit: false,
            assignment_current: true,
            #[cfg(feature = "std")]
            delta_verify: crate::env::get("NIXIE_DELTA_VERIFY").as_deref() == Ok("1"),
            #[cfg(not(feature = "std"))]
            delta_verify: false,
        }
    }

    /// TEMP DIAG helper reused by tests.
    pub fn dbg_tableau(&mut self) -> String {
        use core::fmt::Write;
        let mut out = String::new();
        let _ = writeln!(out, "rows={}", self.tableau.len());
        let keys: Vec<VarId> = self.tableau.keys().copied().collect();
        let mut rows: Vec<(VarId, Arc<LinExpr>)> = keys
            .into_iter()
            .filter_map(|v| self.row_lin(v).map(|r| (v, r)))
            .collect();
        rows.sort_by_key(|(v, _)| *v);
        for (v, row) in rows {
            let _ = writeln!(
                out,
                "  s{} = {:?} + {:?}  [val={:?} lo={:?} hi={:?} basic={}]",
                v,
                row.constant,
                row.terms
                    .iter()
                    .map(|(t, c)| (t.to_string(), c.to_string()))
                    .collect::<Vec<_>>(),
                self.assignment.get(v as usize),
                self.lower
                    .get(v as usize)
                    .and_then(|b| b.as_ref().map(|b| b.value.narrow())),
                self.upper
                    .get(v as usize)
                    .and_then(|b| b.as_ref().map(|b| b.value.narrow())),
                self.basic.get(v as usize).copied().unwrap_or(false),
            );
        }
        out
    }

    /// Grow every per-variable parallel array by exactly one slot, in
    /// lockstep, and return the new (non-basic) variable's id.
    ///
    /// This is the *single* choke point through which `assignment`, `lower`,
    /// `upper` and `basic` gain a slot for an ordinary variable, so the four
    /// arrays can never drift out of length relative to one another. A
    /// matching `NewVar` undo record is pushed so that [`Self::pop`] shrinks
    /// all four together.
    fn register_var(&mut self) -> VarId {
        let id = self.assignment.len() as VarId;
        self.num_vars += 1;
        self.assignment.push(DeltaRational::zero());
        self.lower.push(None);
        self.upper.push(None);
        self.basic.push(false);
        self.bound_ver.push(0);
        // Variables are search-global (Z3 `lar_solver` / Dutertre–de Moura):
        // a VarId, once allocated, is never recycled, so a tableau row may
        // reference it at any decision level.  Only BOUNDS are scoped and
        // trailed.  (Recycling VarIds on pop forced rows to be scoped too,
        // which re-created every atom's row at each level that re-asserted
        // it – thousands of duplicate rows on QF_AUFLIA.)
        id
    }
    /// Ensure every per-variable array covers index `idx`, materializing any
    /// missing slots (contiguously, including gaps) as fresh unconstrained,
    /// non-basic variables via [`Self::register_var`].
    ///
    /// Every code path that can hand a variable index to the tableau or the
    /// bounds arrays routes through this, so a variable index the caller
    /// cached and replayed across a backtrack (which shrank the arrays) – or
    /// any other stale/out-of-range index – can never index past the parallel
    /// arrays and panic. The replayed index is simply reinstated as a fresh
    /// variable, and the `NewVar` undo records pushed here keep `pop` correct.
    fn ensure_var(&mut self, idx: usize) {
        while self.assignment.len() <= idx {
            let _ = self.register_var();
        }
    }
    /// Add a new variable
    pub fn new_var(&mut self) -> VarId {
        self.register_var()
    }
    /// Add a slack variable for a constraint
    fn new_slack(&mut self) -> VarId {
        let id = self.assignment.len() as VarId;
        self.num_slack += 1;
        self.assignment.push(DeltaRational::zero());
        self.lower.push(None);
        self.upper.push(None);
        self.basic.push(true);
        // See `register_var`: slack rows are search-global definitions
        // (`slack = <linear form>`); they constrain nothing until a bound
        // is set on them, so keeping them across backtracks is sound and
        // makes one row serve every level that asserts its atom.
        id
    }

    /// Narrow an exact row back into `LinExpr` form; `None` as soon as any
    /// final coefficient or the constant does not fit `Rational64`.
    fn narrow_big_lin(expr: &BigLinExpr) -> Option<LinExpr> {
        let mut out = LinExpr::new();
        out.constant = narrow_big_r64(&expr.constant)?;
        for (v, c) in &expr.terms {
            if !c.is_zero() {
                out.terms.push((*v, narrow_big_r64(c)?));
            }
        }
        Some(out)
    }

    /// Exact substitution of a WIDE row by the (narrow) entering row of the
    /// current pivot: drop the entering variable's term, add `sc · new_expr`
    /// with `sc` exact. The result stays wide unless everything cancels back
    /// into width ([`Self::narrow_big_lin`] decides where it lands).
    fn substitute_big_row(
        row: &BigLinExpr,
        sc: &num_rational::BigRational,
        entering: &BigLinExpr,
        nonbasic_var: VarId,
    ) -> BigLinExpr {
        let constant = row.constant.clone() + sc * &entering.constant;
        let mut terms: Vec<(VarId, num_rational::BigRational)> = Vec::new();
        let add = |var: VarId,
                   coef: num_rational::BigRational,
                   terms: &mut Vec<(VarId, num_rational::BigRational)>| {
            if coef.is_zero() {
                return;
            }
            match terms.iter_mut().find(|(tv, _)| *tv == var) {
                Some(slot) => slot.1 += coef,
                None => terms.push((var, coef)),
            }
        };
        for (v, c) in &row.terms {
            if *v != nonbasic_var {
                add(*v, c.clone(), &mut terms);
            }
        }
        for (v, c) in &entering.terms {
            add(*v, sc * c, &mut terms);
        }
        terms.retain(|(_, c)| !c.is_zero());
        BigLinExpr { terms, constant }
    }

    /// Get pending propagated bounds
    #[must_use]
    pub fn get_propagated(&self) -> &[PropagatedBound] {
        &self.propagated
    }

    /// Clear propagated bounds
    pub fn clear_propagated(&mut self) {
        self.propagated.clear();
    }
    /// Get the number of original (non-slack) variables
    #[must_use]
    pub fn num_original_vars(&self) -> usize {
        self.num_vars
    }
    /// Get lower bound of a variable (if any)
    #[must_use]
    pub fn get_lower(&self, var: VarId) -> Option<&Bound> {
        self.lower.get(var as usize).and_then(|b| b.as_ref())
    }
    /// Get upper bound of a variable (if any)
    #[must_use]
    pub fn get_upper(&self, var: VarId) -> Option<&Bound> {
        self.upper.get(var as usize).and_then(|b| b.as_ref())
    }

    /// Copy the current bounds (with their full reason sets) from `from` to
    /// `to`, trailed at the CURRENT scope like a fresh assertion.  Used to
    /// re-home a constraint whose original slack lost its defining row (see
    /// `ArithSolver::rehome_stranded_row_bounds`).
    /// Whether `var` carries any bound at all.
    pub fn has_any_bound(&self, var: VarId) -> bool {
        let i = var as usize;
        self.lower.get(i).is_some_and(Option::is_some)
            || self.upper.get(i).is_some_and(Option::is_some)
    }

    /// Whether variable at `idx` is currently basic.
    #[inline]
    pub(super) fn is_basic(&self, idx: usize) -> bool {
        idx < self.basic.len() && self.basic[idx]
    }

    /// A bound changed.  Basic variables' assignments are tableau-derived, so
    /// nothing moves; a non-basic variable's assignment snaps into its new
    /// bound window and the delta propagates to exactly the rows in its
    /// column ([`Self::on_nonbasic_bound_change`]).
    /// Read access for the derive memo stamp (ArithSolver::expr_bound_version
    /// sums these with the tracker-side prop_ver).
    pub(super) fn bound_ver_of(&self, idx: usize) -> Option<u64> {
        self.bound_ver.get(idx).copied()
    }

    /// Full lower bound (with reasons) for variable at `idx`, if any.
    /// Used by the Gomory-cut generator, which needs the bound's *reasons*
    /// to justify the cut as a consequence of the asserted atoms.
    #[inline]
    pub(super) fn bound_lower_at(&self, idx: usize) -> Option<&Bound> {
        self.lower.get(idx).and_then(|b| b.as_ref())
    }
    /// Full upper bound (with reasons); see [`Self::bound_lower_at`].
    #[inline]
    pub(super) fn bound_upper_at(&self, idx: usize) -> Option<&Bound> {
        self.upper.get(idx).and_then(|b| b.as_ref())
    }
}
pub use super::simplex_opt::SimplexOptStatus;

// The implementation's halves, split out so this file holds the struct, its
// configuration and construction, and the small core (issue #64).
mod bounds;
mod check;
mod explain;
mod pivot;
mod rows;
mod scope;

#[cfg(test)]
mod tests;
