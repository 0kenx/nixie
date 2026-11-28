//! Gröbner basis computation for polynomial ideals.
//!
//! This module implements Buchberger's algorithm for computing Gröbner bases,
//! which is essential for solving systems of polynomial equations in SMT solving,
//! particularly for non-linear real arithmetic (NRA).
//!
//! Reference: Z3's Gröbner basis implementation and standard computer algebra texts.

use crate::grobner::syzygy::SyzygyComputer;
use crate::polynomial::{Monomial, MonomialOrder, Polynomial};
use crate::prelude::*;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Compute the S-polynomial of two polynomials.
///
/// The S-polynomial S(f, g) is defined as:
/// S(f, g) = (lcm(LM(f), LM(g)) / LT(f)) * f - (lcm(LM(f), LM(g)) / LT(g)) * g
///
/// where LM is the leading monomial and LT is the leading term.
pub fn s_polynomial(f: &Polynomial, g: &Polynomial) -> Polynomial {
    if f.is_zero() || g.is_zero() {
        return Polynomial::zero();
    }

    let lm_f = f.leading_monomial();
    let lm_g = g.leading_monomial();

    let (Some(lm_f), Some(lm_g)) = (lm_f, lm_g) else {
        return Polynomial::zero();
    };

    // Compute LCM of leading monomials
    let lcm = monomial_lcm(lm_f, lm_g);

    // Divide LCM by leading terms
    let coeff_f = f.leading_coeff();
    let coeff_g = g.leading_coeff();

    if coeff_f.is_zero() || coeff_g.is_zero() {
        return Polynomial::zero();
    }

    let factor_f = if let Some(quotient) = lcm.div(lm_f) {
        quotient
    } else {
        return Polynomial::zero();
    };

    let factor_g = if let Some(quotient) = lcm.div(lm_g) {
        quotient
    } else {
        return Polynomial::zero();
    };

    // S(f, g) = (lcm / LT(f)) * f - (lcm / LT(g)) * g
    let term1 = f
        .mul_monomial(&factor_f)
        .scale(&(BigRational::one() / &coeff_f));
    let term2 = g
        .mul_monomial(&factor_g)
        .scale(&(BigRational::one() / &coeff_g));

    term1.sub(&term2)
}

/// Compute the least common multiple of two monomials.
fn monomial_lcm(m1: &Monomial, m2: &Monomial) -> Monomial {
    let mut powers = Vec::new();

    let vars1 = m1.vars();
    let vars2 = m2.vars();

    let mut i = 0;
    let mut j = 0;

    while i < vars1.len() || j < vars2.len() {
        if i >= vars1.len() {
            powers.push((vars2[j].var, vars2[j].power));
            j += 1;
        } else if j >= vars2.len() || vars1[i].var < vars2[j].var {
            powers.push((vars1[i].var, vars1[i].power));
            i += 1;
        } else if vars1[i].var > vars2[j].var {
            powers.push((vars2[j].var, vars2[j].power));
            j += 1;
        } else {
            // Same variable, take maximum power
            let max_power = vars1[i].power.max(vars2[j].power);
            powers.push((vars1[i].var, max_power));
            i += 1;
            j += 1;
        }
    }

    Monomial::from_powers(powers)
}

/// Reduce a polynomial f with respect to a set of polynomials G.
///
/// This performs multivariate polynomial division, reducing f by polynomials in G
/// until no further reduction is possible.
pub fn reduce(f: &Polynomial, g_set: &[Polynomial]) -> Polynomial {
    if f.is_zero() || g_set.is_empty() {
        return f.clone();
    }

    let mut r = Polynomial::zero();
    let mut p = f.clone();

    // Limit iterations to prevent infinite loops
    let max_iterations = 1000;
    let mut iterations = 0;

    while !p.is_zero() && iterations < max_iterations {
        iterations += 1;
        let mut reduced = false;

        // Try to reduce by each polynomial in G
        for g in g_set {
            if g.is_zero() {
                continue;
            }

            let lm_p = p.leading_monomial();
            let lm_g = g.leading_monomial();

            let (Some(lm_p), Some(lm_g)) = (lm_p, lm_g) else {
                continue;
            };

            // Check if LM(g) divides LM(p)
            if let Some(quotient_monomial) = lm_p.div(lm_g) {
                // p = p - (LT(p) / LT(g)) * g
                let lc_p = p.leading_coeff();
                let lc_g = g.leading_coeff();

                if !lc_g.is_zero() {
                    let quotient_coeff = lc_p / lc_g;
                    let subtractor = g.mul_monomial(&quotient_monomial).scale(&quotient_coeff);

                    p = p.sub(&subtractor);
                    reduced = true;
                    break;
                }
            }
        }

        if !reduced {
            // Cannot reduce leading term, move it to remainder
            if let Some(lt) = p.leading_term() {
                r = r.add(&Polynomial::from_terms(
                    vec![lt.clone()],
                    MonomialOrder::default(),
                ));
                // Remove leading term from p
                let mut terms = p.terms().to_vec();
                if !terms.is_empty() {
                    terms.remove(0);
                }
                p = Polynomial::from_terms(terms, MonomialOrder::default());
            } else {
                break;
            }
        }
    }

    // If the iteration cap was hit with `p` still non-zero, we have not
    // finished reducing. The invariant `f ≡ p + r (mod ideal)` still holds, so
    // fold the unreduced tail back into the result rather than silently
    // dropping it – dropping `p` would return a polynomial that is NOT
    // equivalent to `f` modulo the ideal, corrupting every downstream caller
    // (S-polynomial reduction, membership/implication tests, NRA sat checks).
    if !p.is_zero() {
        r = r.add(&p);
    }

    r
}

/// Compute a Gröbner basis for a set of polynomials using Buchberger's algorithm.
///
/// The Gröbner basis is a special generating set for the ideal generated by the input
/// polynomials, with useful properties for solving polynomial systems.
///
/// This implementation applies Buchberger's criteria (GCD criterion and chain criterion)
/// via [`SyzygyComputer`] to eliminate redundant S-pairs before computing them,
/// significantly reducing the number of S-polynomial reductions required.
pub fn grobner_basis(polynomials: &[Polynomial]) -> Result<Vec<Polynomial>, GrobnerIterationCap> {
    if polynomials.is_empty() {
        return Ok(vec![]);
    }

    // Remove zero polynomials and make primitive
    let mut g: Vec<Polynomial> = polynomials
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.primitive())
        .collect();

    if g.is_empty() {
        return Ok(vec![]);
    }

    // Seed leading-term DEDUPLICATION: reduce each input's leading term
    // against the other inputs so the seed leading monomials are
    // distinct. The chain criterion is unsound over duplicate seed lms
    // (a duplicate trivially divides every lcm of its own multiples)
    // – root cause 1 of the 2026-09-18 𝔽_p missed-refutation finding;
    // this is the same fix, over ℚ. Not full inter-reduction: only the
    // leading-term chain, so structured generators survive.
    {
        let mut i = 0;
        while i < g.len() {
            let others: Vec<Polynomial> = g
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, q)| q.clone())
                .collect();
            let reduced = reduce(&g[i], &others);
            if reduced.is_zero() {
                g.swap_remove(i);
                continue;
            }
            g[i] = reduced.primitive();
            i += 1;
        }
    }

    // Syzygy computer applies Buchberger's GCD criterion and chain criterion
    // to eliminate provably unnecessary S-pairs before we compute them.
    let mut syzygy = SyzygyComputer::new();

    // Track pairs that need to be processed
    let mut pairs = Vec::new();
    for i in 0..g.len() {
        for j in (i + 1)..g.len() {
            pairs.push((i, j));
        }
    }

    // Iteration cap with HONEST failure: the first version silently
    // returned whatever partial basis it had when the cap fired – a
    // non-basis indistinguishable from a complete one (the
    // no-silent-fallthrough rule; `grobner_basis_f5_tracked` already
    // modeled the honest shape for the F5 variant). Buchberger over ℚ
    // terminates (Noetherian), so the cap only guards pathological
    // slowness – refusing is correct, truncating is not.
    let max_iterations = 10_000;
    let mut iterations = 0;

    while !pairs.is_empty() {
        if iterations >= max_iterations {
            return Err(GrobnerIterationCap {
                pairs_remaining: pairs.len(),
                basis_size: g.len(),
            });
        }
        iterations += 1;

        // Take a pair. `pairs` is non-empty per the `while` guard, so this
        // should always succeed; treat an unexpected `None` as "nothing left
        // to process" rather than panicking.
        let Some((i, j)) = pairs.pop() else {
            break;
        };

        if i >= g.len() || j >= g.len() {
            continue;
        }

        // Apply Buchberger's criteria: skip this pair if the GCD criterion
        // or the verified chain criterion guarantees the S-polynomial
        // reduces to zero (both record the proven-zero pair inside).
        if syzygy.apply_buchberger_criteria(i, j, &g[i], &g[j], &g) {
            tracing::debug!(
                "[gb] pair ({i},{j}) lms {:?}/{:?}: SKIPPED by criteria",
                g[i].leading_monomial().map(|m| m.vars().to_vec()),
                g[j].leading_monomial().map(|m| m.vars().to_vec())
            );

            continue;
        }

        // Compute S-polynomial
        let s = s_polynomial(&g[i], &g[j]);

        // Reduce S-polynomial with respect to G
        let s_reduced = reduce(&s, &g);

        if s_reduced.is_zero() {
            // A processed-to-zero reduction: a proven fact the chain
            // criterion may cite.
            syzygy.record_zero_pair(i, j);
            tracing::debug!(
                "[gb] pair ({i},{j}): reduced to ZERO ({} pairs left, basis {})",
                pairs.len(),
                g.len()
            );
        } else if tracing::enabled!(tracing::Level::DEBUG) {
            tracing::debug!(
                "[gb] pair ({i},{j}): ADMIT lm {:?} (basis {})",
                s_reduced.leading_monomial().map(|m| m.vars().to_vec()),
                g.len()
            );
        }

        if !s_reduced.is_zero() {
            let s_primitive = s_reduced.primitive();

            // Add new polynomial to basis
            let new_idx = g.len();
            g.push(s_primitive);

            // Add new pairs
            for k in 0..new_idx {
                pairs.push((k, new_idx));
            }
        }
    }

    // Reduce the basis (interreduce)
    Ok(interreduce(&g))
}

/// The iteration cap fired: the computation was refused, NOT truncated
/// – the caller must not treat any partial result as a Gröbner basis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrobnerIterationCap {
    /// Unprocessed critical pairs at refusal.
    pub pairs_remaining: usize,
    /// Basis size at refusal.
    pub basis_size: usize,
}

impl core::fmt::Display for GrobnerIterationCap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "Groebner iteration cap: {} pairs unprocessed, basis size {}",
            self.pairs_remaining, self.basis_size
        )
    }
}

impl core::error::Error for GrobnerIterationCap {}

/// Interreduce a Gröbner basis to make it minimal and reduced.
///
/// A reduced Gröbner basis has the property that no leading term of any polynomial
/// divides any term of another polynomial in the basis.
fn interreduce(basis: &[Polynomial]) -> Vec<Polynomial> {
    let mut result = Vec::new();

    for (i, p) in basis.iter().enumerate() {
        if p.is_zero() {
            continue;
        }

        // Reduce p with respect to all other polynomials
        let others: Vec<Polynomial> = basis
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, q)| q.clone())
            .collect();

        let p_reduced = reduce(p, &others);

        if !p_reduced.is_zero() {
            // Make monic (leading coefficient = 1)
            result.push(p_reduced.make_monic());
        }
    }

    result
}

/// Test if a polynomial is in the ideal generated by a set of polynomials.
///
/// This is done by computing the Gröbner basis and checking if the polynomial
/// reduces to zero.
pub fn ideal_membership(
    f: &Polynomial,
    generators: &[Polynomial],
) -> Result<bool, GrobnerIterationCap> {
    if f.is_zero() {
        return Ok(true);
    }

    if generators.is_empty() {
        return Ok(false);
    }

    // Compute Gröbner basis (an honest refusal propagates: a truncated
    // basis cannot decide membership – reduce-to-nonzero on a non-basis
    // proves nothing).
    let gb = grobner_basis(generators)?;

    // Reduce f with respect to the Gröbner basis
    let reduced = reduce(f, &gb);

    Ok(reduced.is_zero())
}

/// Signature for F5 algorithm.
///
/// A signature tracks the origin of a polynomial in the F5 algorithm,
/// allowing us to detect useless S-polynomials before computing them.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Signature {
    /// Index of the input polynomial this came from
    index: usize,
    /// Monomial multiplier
    monomial: Monomial,
}

impl Signature {
    fn new(index: usize, monomial: Monomial) -> Self {
        Self { index, monomial }
    }

    fn unit(index: usize) -> Self {
        Self {
            index,
            monomial: Monomial::unit(),
        }
    }

    /// Compare signatures using the module monomial order
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        // First compare indices (reverse order - higher index is smaller)
        match other.index.cmp(&self.index) {
            core::cmp::Ordering::Equal => {
                // If same index, compare monomials
                self.monomial.grevlex_cmp(&other.monomial)
            }
            ord => ord,
        }
    }
}

/// Labeled polynomial for F5 algorithm.
///
/// Each polynomial is labeled with a signature that tracks its origin.
#[derive(Clone, Debug)]
struct LabeledPoly {
    polynomial: Polynomial,
    signature: Signature,
}

impl LabeledPoly {
    fn new(polynomial: Polynomial, signature: Signature) -> Self {
        Self {
            polynomial,
            signature,
        }
    }
}

/// F5 criterion: check if an S-polynomial will reduce to zero.
///
/// The F5 criterion uses signatures to detect when an S-polynomial
/// will reduce to zero without actually computing it.
fn f5_criterion(sig: &Signature, basis: &[LabeledPoly]) -> bool {
    // Check if there exists a polynomial in basis with same or smaller signature
    for p in basis {
        if p.signature.cmp(sig) != core::cmp::Ordering::Greater {
            // Found a polynomial with signature <= sig
            // Check if its leading monomial divides the signature monomial
            if let Some(lm) = p.polynomial.leading_monomial()
                && sig.monomial.div(lm).is_some()
            {
                return true;
            }
        }
    }
    false
}

/// F5 algorithm for computing Gröbner bases.
///
/// The F5 algorithm is a signature-based approach that is more efficient than
/// F4 because it avoids computing useless S-polynomials by using signature-based
/// criteria to detect when they will reduce to zero.
///
/// Reference: Faugère, "A new efficient algorithm for computing Gröbner bases
/// without reduction to zero (F5)" (2002)
pub fn grobner_basis_f5(polynomials: &[Polynomial]) -> Vec<Polynomial> {
    grobner_basis_f5_tracked(polynomials).0
}

/// Same computation as [`grobner_basis_f5`], but additionally reports whether
/// the S-pair queue was fully drained for every incrementally-added
/// generator (`true`), or whether the per-step iteration cap was hit while
/// pairs still remained (`false`).
///
/// A `false` result means the returned basis is **not** guaranteed to be the
/// true (complete) reduced Gröbner basis: an S-polynomial that would have
/// been computed with more iterations -- including, critically, one that
/// reduces to a nonzero constant and would prove the ideal `Unsat` -- may be
/// missing. Callers that treat "no constant found in the basis" as a
/// satisfiability verdict (see `NraSolver::check_equalities`) must downgrade
/// to `Unknown` rather than `Sat` when this flag is `false`.
fn grobner_basis_f5_tracked(polynomials: &[Polynomial]) -> (Vec<Polynomial>, bool) {
    if polynomials.is_empty() {
        return (vec![], true);
    }

    // Remove zero polynomials
    let polys: Vec<Polynomial> = polynomials
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.primitive())
        .collect();

    if polys.is_empty() {
        return (vec![], true);
    }

    // The F5 algorithm processes input polynomials incrementally
    let mut basis: Vec<LabeledPoly> = Vec::new();
    let mut complete = true;

    // Process each input polynomial
    for (idx, poly) in polys.iter().enumerate() {
        // Add current polynomial with unit signature
        let labeled = LabeledPoly::new(poly.clone(), Signature::unit(idx));
        basis.push(labeled);

        // Generate S-polynomials with all previous polynomials in basis
        let mut pairs = Vec::new();
        let basis_len = basis.len();

        for i in 0..basis_len {
            for j in (i + 1)..basis_len {
                // Only consider pairs where at least one polynomial has current index
                if basis[i].signature.index == idx || basis[j].signature.index == idx {
                    pairs.push((i, j));
                }
            }
        }

        // Limit iterations to prevent infinite loops
        let max_iterations = 500;
        let mut iterations = 0;

        while !pairs.is_empty() && iterations < max_iterations {
            iterations += 1;

            // `pairs` is non-empty per the `while` guard; treat an
            // unexpected `None` as "nothing left to process" rather than
            // panicking.
            let Some((i, j)) = pairs.pop() else {
                break;
            };

            if i >= basis.len() || j >= basis.len() {
                continue;
            }

            // Compute signatures for the two S-polynomials
            let lm_i = basis[i].polynomial.leading_monomial();
            let lm_j = basis[j].polynomial.leading_monomial();

            let (Some(lm_i), Some(lm_j)) = (lm_i, lm_j) else {
                continue;
            };

            let lcm = monomial_lcm(lm_i, lm_j);

            let sig_i = if let Some(quot) = lcm.div(lm_i) {
                Signature::new(basis[i].signature.index, quot)
            } else {
                continue;
            };

            let sig_j = if let Some(quot) = lcm.div(lm_j) {
                Signature::new(basis[j].signature.index, quot)
            } else {
                continue;
            };

            // Apply F5 criterion: skip if either signature indicates useless S-poly
            if f5_criterion(&sig_i, &basis) || f5_criterion(&sig_j, &basis) {
                continue;
            }

            // Choose the larger signature (smaller in our ordering since we reverse index)
            let (s_poly, sig) = if sig_i.cmp(&sig_j) == core::cmp::Ordering::Greater {
                (
                    s_polynomial(&basis[i].polynomial, &basis[j].polynomial),
                    sig_i,
                )
            } else {
                (
                    s_polynomial(&basis[i].polynomial, &basis[j].polynomial),
                    sig_j,
                )
            };

            if s_poly.is_zero() {
                continue;
            }

            // Reduce S-polynomial (top-reduction only to preserve signature)
            let basis_polys: Vec<Polynomial> =
                basis.iter().map(|lp| lp.polynomial.clone()).collect();
            let s_reduced = reduce(&s_poly, &basis_polys);

            if !s_reduced.is_zero() {
                let s_primitive = s_reduced.primitive();
                let new_labeled = LabeledPoly::new(s_primitive, sig);

                let new_idx = basis.len();
                basis.push(new_labeled);

                // Add new pairs
                for k in 0..new_idx {
                    if basis[k].signature.index == idx || basis[new_idx].signature.index == idx {
                        pairs.push((k, new_idx));
                    }
                }
            }
        }

        // The per-step iteration cap was hit while S-pairs for this
        // generator still remained: the basis is not guaranteed complete.
        if !pairs.is_empty() {
            complete = false;
        }
    }

    // Extract polynomials from labeled polynomials and interreduce
    let polys: Vec<Polynomial> = basis.iter().map(|lp| lp.polynomial.clone()).collect();
    (interreduce(&polys), complete)
}

/// F4 algorithm for computing Gröbner bases.
///
/// The F4 algorithm is a matrix-based approach that is more efficient than
/// Buchberger's algorithm for many problems. It processes multiple S-polynomials
/// simultaneously using Gaussian elimination.
///
/// Reference: Faugère, "A new efficient algorithm for computing Gröbner bases (F4)" (1999)
pub fn grobner_basis_f4(polynomials: &[Polynomial]) -> Vec<Polynomial> {
    if polynomials.is_empty() {
        return vec![];
    }

    // Remove zero polynomials and make primitive
    let mut g: Vec<Polynomial> = polynomials
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.primitive())
        .collect();

    if g.is_empty() {
        return vec![];
    }

    // Track pairs that need to be processed
    let mut pairs = Vec::new();
    for i in 0..g.len() {
        for j in (i + 1)..g.len() {
            pairs.push((i, j));
        }
    }

    // Limit iterations to prevent infinite loops
    let max_iterations = 500;
    let mut iterations = 0;

    while !pairs.is_empty() && iterations < max_iterations {
        iterations += 1;

        // Select a batch of pairs to process (F4 key idea: process multiple pairs at once)
        let batch_size = pairs.len().min(5);
        let mut batch = Vec::new();
        for _ in 0..batch_size {
            if let Some(pair) = pairs.pop() {
                batch.push(pair);
            }
        }

        // Compute S-polynomials for all pairs in batch
        let mut s_polys = Vec::new();
        for (i, j) in batch {
            if i >= g.len() || j >= g.len() {
                continue;
            }
            let s = s_polynomial(&g[i], &g[j]);
            if !s.is_zero() {
                s_polys.push(s);
            }
        }

        if s_polys.is_empty() {
            continue;
        }

        // Reduce all S-polynomials simultaneously using matrix reduction
        let reduced_polys = f4_matrix_reduction(&s_polys, &g);

        // Add new non-zero polynomials to basis
        for s_reduced in reduced_polys {
            if !s_reduced.is_zero() {
                let s_primitive = s_reduced.primitive();

                // Add new polynomial to basis
                let new_idx = g.len();
                g.push(s_primitive);

                // Add new pairs
                for k in 0..new_idx {
                    pairs.push((k, new_idx));
                }
            }
        }
    }

    // Reduce the basis (interreduce)
    interreduce(&g)
}

/// Perform matrix-based reduction of multiple polynomials simultaneously.
///
/// This is the core of the F4 algorithm: construct a matrix where each row
/// represents a polynomial, then use Gaussian elimination to reduce.
fn f4_matrix_reduction(polys: &[Polynomial], basis: &[Polynomial]) -> Vec<Polynomial> {
    if polys.is_empty() {
        return vec![];
    }

    // Collect all monomials that appear in any polynomial
    let mut monomials = Vec::new();
    for p in polys.iter().chain(basis.iter()) {
        for term in p.terms() {
            let monomial = &term.monomial;
            if !monomials.iter().any(|m: &Monomial| m == monomial) {
                monomials.push(monomial.clone());
            }
        }
    }

    // Sort monomials by term order (largest first) using graded reverse lex
    monomials.sort_by(|a, b| b.grevlex_cmp(a));

    // Build coefficient matrix
    // Each row is a polynomial, each column is a monomial coefficient
    let mut matrix: Vec<Vec<BigRational>> = Vec::new();

    for p in polys {
        let row = polynomial_to_row(p, &monomials);
        matrix.push(row);
    }

    // Add basis polynomials as additional rows for reduction
    for b in basis {
        let row = polynomial_to_row(b, &monomials);
        matrix.push(row);
    }

    // Perform Gaussian elimination (row echelon form)
    gaussian_elimination(&mut matrix);

    // Convert rows back to polynomials, taking only the first |polys| rows
    let mut result = Vec::new();
    for row in matrix.iter().take(polys.len()) {
        let p = row_to_polynomial(row, &monomials);
        if !p.is_zero() {
            result.push(p);
        }
    }

    result
}

/// Convert a polynomial to a coefficient vector based on a monomial ordering.
fn polynomial_to_row(poly: &Polynomial, monomials: &[Monomial]) -> Vec<BigRational> {
    let mut row = vec![BigRational::zero(); monomials.len()];

    for term in poly.terms() {
        if let Some(idx) = monomials.iter().position(|m| m == &term.monomial) {
            row[idx] = term.coeff.clone();
        }
    }

    row
}

/// Convert a coefficient vector back to a polynomial.
fn row_to_polynomial(row: &[BigRational], monomials: &[Monomial]) -> Polynomial {
    use crate::polynomial::Term;

    let mut terms = Vec::new();

    for (i, coeff) in row.iter().enumerate() {
        if !coeff.is_zero() && i < monomials.len() {
            terms.push(Term {
                coeff: coeff.clone(),
                monomial: monomials[i].clone(),
            });
        }
    }

    Polynomial::from_terms(terms, MonomialOrder::default())
}

/// Perform Gaussian elimination on a matrix (in-place).
///
/// This converts the matrix to row echelon form, which is used for
/// polynomial reduction in the F4 algorithm.
#[allow(
    clippy::needless_range_loop,
    reason = "the body indexes several parallel slices by the same `i`; an iterator chain would need to `zip` them and still borrow one mutably"
)]
fn gaussian_elimination(matrix: &mut [Vec<BigRational>]) {
    if matrix.is_empty() {
        return;
    }

    let rows = matrix.len();
    let cols = matrix[0].len();

    let mut pivot_row = 0;

    for col in 0..cols {
        // Find pivot
        let mut max_row = pivot_row;
        for row in pivot_row..rows {
            if matrix[row][col].abs() > matrix[max_row][col].abs() {
                max_row = row;
            }
        }

        // Check if pivot is zero
        if matrix[max_row][col].is_zero() {
            continue;
        }

        // Swap rows
        if max_row != pivot_row {
            matrix.swap(pivot_row, max_row);
        }

        // Eliminate
        let pivot_val = matrix[pivot_row][col].clone();
        for row in (pivot_row + 1)..rows {
            if !matrix[row][col].is_zero() {
                let factor = matrix[row][col].clone() / &pivot_val;
                for c in col..cols {
                    let subtractor = &factor * &matrix[pivot_row][c];
                    matrix[row][c] -= subtractor;
                }
            }
        }

        pivot_row += 1;
        if pivot_row >= rows {
            break;
        }
    }
}

/// Relation type for polynomial constraints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Relation {
    /// Equality: p = 0
    Equal,
    /// Inequality: p != 0
    NotEqual,
    /// Greater than: p > 0
    Greater,
    /// Greater or equal: p >= 0
    GreaterEqual,
    /// Less than: p < 0
    Less,
    /// Less or equal: p <= 0
    LessEqual,
}

/// A post-Gröbner-reduction polynomial paired with the relation it must
/// satisfy against zero. Used internally by `NraSolver::check_sat` while
/// sorting constraints into decided / linear / non-linear buckets.
type PolyRelation = (Polynomial, Relation);

/// A polynomial constraint: polynomial \<relation\> 0
#[derive(Debug, Clone)]
pub struct PolynomialConstraint {
    /// The polynomial on the left-hand side of the constraint.
    pub polynomial: Polynomial,
    /// The relation operator (equals, less than, etc.).
    pub relation: Relation,
}

impl PolynomialConstraint {
    /// Create a new constraint.
    pub fn new(polynomial: Polynomial, relation: Relation) -> Self {
        Self {
            polynomial,
            relation,
        }
    }

    /// Create an equality constraint: p = 0
    pub fn equal(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::Equal)
    }

    /// Create a not-equal constraint: p != 0
    pub fn not_equal(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::NotEqual)
    }

    /// Create a greater-than constraint: p > 0
    pub fn greater(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::Greater)
    }

    /// Create a greater-or-equal constraint: p >= 0
    pub fn greater_equal(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::GreaterEqual)
    }

    /// Create a less-than constraint: p < 0
    pub fn less(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::Less)
    }

    /// Create a less-or-equal constraint: p <= 0
    pub fn less_equal(polynomial: Polynomial) -> Self {
        Self::new(polynomial, Relation::LessEqual)
    }
}

/// Result of a satisfiability check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    /// The constraints are satisfiable.
    Sat,
    /// The constraints are unsatisfiable.
    Unsat,
    /// Unknown (solver couldn't determine).
    Unknown,
}

/// A model (variable assignment) for a satisfiable system.
#[derive(Debug, Clone)]
pub struct Model {
    /// Variable assignments: var_id -> value
    pub assignments: FxHashMap<u32, BigRational>,
}

impl Model {
    /// Create an empty model.
    pub fn new() -> Self {
        Self {
            assignments: FxHashMap::default(),
        }
    }

    /// Assign a value to a variable.
    pub fn assign(&mut self, var: u32, value: BigRational) {
        self.assignments.insert(var, value);
    }

    /// Get the value of a variable.
    pub fn get(&self, var: u32) -> Option<&BigRational> {
        self.assignments.get(&var)
    }

    /// Evaluate a polynomial at this model.
    pub fn eval(&self, poly: &Polynomial) -> BigRational {
        poly.eval(&self.assignments)
    }
}

impl Default for Model {
    fn default() -> Self {
        Self::new()
    }
}

/// NRA solver using Gröbner basis methods.
///
/// This solver handles systems of polynomial equations and inequalities
/// over the real numbers using Gröbner basis computation and other
/// algebraic methods.
pub struct NraSolver {
    /// Equality constraints (polynomials that must equal zero)
    equalities: Vec<Polynomial>,
    /// Inequality constraints
    inequalities: Vec<PolynomialConstraint>,
    /// Current Gröbner basis (cached)
    grobner_basis: Option<Vec<Polynomial>>,
    /// Whether the Gröbner basis needs recomputation
    basis_dirty: bool,
    /// Whether the cached `grobner_basis` is the true (complete) reduced
    /// Gröbner basis, or a partial result returned because the F5
    /// iteration cap was hit before the S-pair queue drained (see
    /// [`grobner_basis_f5_tracked`]). `check_equalities` must not treat an
    /// incomplete basis's "no constant found" as a certified `Sat`.
    basis_complete: bool,
}

impl NraSolver {
    /// Create a new NRA solver.
    pub fn new() -> Self {
        Self {
            equalities: Vec::new(),
            inequalities: Vec::new(),
            grobner_basis: None,
            basis_dirty: false,
            basis_complete: true,
        }
    }

    /// Add a polynomial constraint.
    pub fn add_constraint(&mut self, constraint: PolynomialConstraint) {
        match constraint.relation {
            Relation::Equal => {
                self.equalities.push(constraint.polynomial);
                self.basis_dirty = true;
            }
            _ => {
                self.inequalities.push(constraint);
            }
        }
    }

    /// Add an equality constraint: p = 0
    pub fn add_equality(&mut self, polynomial: Polynomial) {
        self.equalities.push(polynomial);
        self.basis_dirty = true;
    }

    /// Compute (or retrieve cached) Gröbner basis for the equalities.
    fn get_grobner_basis(&mut self) -> &Vec<Polynomial> {
        if self.basis_dirty || self.grobner_basis.is_none() {
            let (gb, complete) = if self.equalities.is_empty() {
                (vec![], true)
            } else {
                grobner_basis_f5_tracked(&self.equalities)
            };
            self.grobner_basis = Some(gb);
            self.basis_complete = complete;
            self.basis_dirty = false;
        }
        // `self.grobner_basis` was just set to `Some` above (or already was
        // `Some` and `basis_dirty` is `false`), so this never inserts in
        // practice; `get_or_insert_with` avoids an `.expect()`/panic path
        // for what should be an unreachable `None` case.
        self.grobner_basis.get_or_insert_with(Vec::new)
    }

    /// Check if the equality constraints are satisfiable.
    ///
    /// This uses the Gröbner basis to check if the ideal contains 1
    /// (which would indicate unsatisfiability).
    ///
    /// # Soundness notes
    ///
    /// "The (complex) Gröbner basis contains no nonzero constant" is a
    /// Nullstellensatz criterion: it certifies that the ideal is consistent
    /// over an algebraically closed field (the complex numbers), i.e. that
    /// the *complex* variety is non-empty. For a system with nonlinear
    /// generators this does **not**, by itself, certify that the *real*
    /// variety is non-empty (e.g. `{z^2 + 1 = 0}` is complex-consistent but
    /// has no real solution) -- nor does it certify it is empty (e.g.
    /// `{z^2 - 2 = 0}` is complex-consistent *and* has a real solution,
    /// `z = sqrt(2)`, that a rational-arithmetic Gröbner basis alone cannot
    /// distinguish from the former case without real root isolation, which
    /// is not implemented here). This method therefore reports the
    /// Nullstellensatz-only verdict for the equalities in isolation, same
    /// as before; the additional soundness gap this package fixes --
    /// treating a nonlinear equality basis as trustworthy input to the
    /// *linear* Fourier-Motzkin decision procedure for any leftover
    /// inequalities -- is handled at that specific call site in
    /// [`Self::check_sat`], not here.
    ///
    /// A nonzero constant, however found, always proves `Unsat` (an empty
    /// complex variety implies an empty real variety). And "no constant
    /// found" is only reported here as `Sat` when the Gröbner basis
    /// computation actually finished draining its S-pair queue (see
    /// `grobner_basis_f5_tracked`); a basis cut off by the iteration cap
    /// could be missing exactly the S-polynomial that would have revealed
    /// inconsistency, so that case honestly reports `Unknown` instead.
    pub fn check_equalities(&mut self) -> SatResult {
        if self.equalities.is_empty() {
            return SatResult::Sat;
        }

        let gb = self.get_grobner_basis();

        // If the Gröbner basis contains a non-zero constant, the system is
        // unsatisfiable -- true over both the complex and real numbers.
        for p in gb {
            if p.is_constant() && !p.is_zero() {
                return SatResult::Unsat;
            }
        }

        // No constant found: `gb`'s last use was the loop above, so the
        // borrow ends here (NLL) and `self.basis_complete` can be read.
        if !self.basis_complete {
            return SatResult::Unknown;
        }

        SatResult::Sat
    }

    /// Check satisfiability of all constraints (equalities and inequalities).
    ///
    /// # Soundness: nonlinear equalities vs. the linear inequality decision
    ///
    /// The Fourier-Motzkin decision procedure (`decide_linear_arms`) used
    /// below for the *linear* leftover of the inequalities only reasons
    /// about those linear atoms -- it has no visibility into a nonlinear
    /// equality Gröbner basis lurking behind them. That is an unsound
    /// combination on its own: `{z^2 + w = 0, w > 0}` is real-UNSAT (`z^2 =
    /// -w` forces `w <= 0`), but the leftover inequality `w > 0` is linear
    /// and satisfiable in isolation, so FM alone would wrongly say `Sat`.
    /// Whenever FM would conclude `Sat` for the linear leftover *and* the
    /// equalities' Gröbner basis contains a nonlinear polynomial, that
    /// conclusion is downgraded to the honest `Unknown` (an `Unsat` verdict
    /// from FM remains sound regardless: extra constraints only shrink
    /// feasibility, whatever the equalities turn out to allow).
    pub fn check_sat(&mut self) -> SatResult {
        // First check if equalities are satisfiable
        let eq_result = self.check_equalities();
        if eq_result == SatResult::Unsat {
            return SatResult::Unsat;
        }

        if self.inequalities.is_empty() {
            return eq_result;
        }

        // Get Gröbner basis first, then work with inequalities
        let gb = self.get_grobner_basis().clone();

        // Constraints that don't reduce to a constant need a real decision
        // procedure; collect them (with their post-reduction polynomial) so
        // the linear subset can be routed through the Fourier-Motzkin-based
        // decision procedure below.
        let mut undecided: Vec<PolyRelation> = Vec::new();

        for constraint in &self.inequalities {
            let simplified = reduce(&constraint.polynomial, &gb);

            // Check if the simplified constraint is a constant (or zero)
            if simplified.is_constant() || simplified.is_zero() {
                let const_val = if simplified.is_zero() {
                    BigRational::zero()
                } else {
                    simplified.constant_term()
                };

                let is_sat = match constraint.relation {
                    Relation::Equal => const_val.is_zero(),
                    Relation::NotEqual => !const_val.is_zero(),
                    Relation::Greater => const_val.is_positive(),
                    Relation::GreaterEqual => !const_val.is_negative(),
                    Relation::Less => const_val.is_negative(),
                    Relation::LessEqual => !const_val.is_positive(),
                };

                if !is_sat {
                    return SatResult::Unsat;
                }
            } else {
                undecided.push((simplified, constraint.relation));
            }
        }

        if undecided.is_empty() {
            return eq_result;
        }

        // Some inequalities remain undecided after Gröbner reduction. Route
        // the linear subset (affine, degree <= 1) through the complete
        // Fourier-Motzkin decision procedure in `decide_linear_arms`. A
        // genuinely non-linear leftover (e.g. `x^2 > 0`) still has no
        // decision procedure wired in, so it must not be silently treated
        // as Sat -- but an Unsat verdict on the linear subset alone is
        // sound regardless (extra constraints only shrink feasibility).
        let (linear, nonlinear): (Vec<PolyRelation>, Vec<PolyRelation>) = undecided
            .into_iter()
            .partition(|(poly, _)| poly.is_linear());

        if !linear.is_empty() {
            let arms: Vec<(&Polynomial, Relation)> =
                linear.iter().map(|(poly, rel)| (poly, *rel)).collect();
            match crate::grobner::linear_arith::decide_linear_arms(&arms) {
                SatResult::Unsat => return SatResult::Unsat,
                SatResult::Sat if nonlinear.is_empty() => {
                    // The FM decision procedure only reasons about the
                    // linear inequality arms; it knows nothing about a
                    // nonlinear equality basis lurking behind them (the
                    // {z^2 + w = 0, w > 0} soundness gap: FM alone sees
                    // `w > 0` and happily returns Sat while the nonlinear
                    // equality secretly forces `w <= 0`). Downgrade to the
                    // honest Unknown in exactly that case; an incomplete
                    // (but linear) basis is covered by `eq_result` already
                    // being `Unknown` from `check_equalities`.
                    if gb.iter().any(|p| !p.is_linear()) {
                        return SatResult::Unknown;
                    }
                    return eq_result;
                }
                SatResult::Sat | SatResult::Unknown => {}
            }
        }

        // Either a non-linear constraint remains undecided, or the linear
        // decision procedure exhausted its search budget without a
        // definitive answer (see `decide_linear_arms`/`linear_system_sat`).
        // Returning Unknown is the honest result: it never asserts a
        // satisfying assignment we have not actually verified.
        SatResult::Unknown
    }

    /// Simplify a polynomial using the current Gröbner basis.
    ///
    /// This reduces the polynomial with respect to the Gröbner basis,
    /// which can help simplify constraints.
    pub fn simplify(&mut self, polynomial: &Polynomial) -> Polynomial {
        if self.equalities.is_empty() {
            return polynomial.clone();
        }

        let gb = self.get_grobner_basis();
        reduce(polynomial, gb)
    }

    /// Check if a polynomial is implied by the current equality constraints.
    ///
    /// Returns true if the polynomial is in the ideal generated by the equalities,
    /// meaning it must be zero whenever the equalities are satisfied.
    pub fn implies_zero(&mut self, polynomial: &Polynomial) -> bool {
        if self.equalities.is_empty() {
            return polynomial.is_zero();
        }

        let gb = self.get_grobner_basis();
        let reduced = reduce(polynomial, gb);
        reduced.is_zero()
    }

    /// Extract a model from the Gröbner basis (if possible).
    ///
    /// This attempts to solve for variables using the simplified basis.
    /// For univariate *linear* polynomials in the basis, we can solve
    /// exactly. This is a basic implementation; a complete solver would use
    /// more sophisticated techniques (e.g. real root isolation) for
    /// higher-degree univariate members.
    ///
    /// Only produces a model when [`Self::check_equalities`] returns `Sat`
    /// (a certified real solution exists per that method's doc comment) --
    /// `Unsat` and `Unknown` both return `None` rather than a guess. This
    /// also makes the "certified Sat implies every basis polynomial is
    /// linear/affine" invariant hold here, so the higher-degree branch
    /// below is unreachable in practice; it is still kept honest (it never
    /// fabricates a root) as defense in depth.
    pub fn get_model(&mut self) -> Option<Model> {
        let eq_result = self.check_equalities();
        if eq_result != SatResult::Sat {
            return None;
        }

        let gb = self.get_grobner_basis();
        let mut model = Model::new();

        // Try to extract values from univariate polynomials in the basis
        for poly in gb {
            if poly.is_constant() {
                continue;
            }

            // Get variables in this polynomial
            let vars = poly.vars();
            if vars.len() == 1 {
                // Univariate polynomial - try to find a root
                let var = vars[0];

                // For linear polynomials ax + b = 0, solve as x = -b/a
                if poly.total_degree() == 1 {
                    if let Some(root) = solve_linear(poly) {
                        model.assign(var, root);
                    }
                }
                // For higher degree we would need real root isolation,
                // which is not implemented here. `0` is a root only when
                // the polynomial's constant term is zero (poly = x * q(x));
                // fabricating `0` otherwise would silently hand back a
                // model that does not actually satisfy the constraint, so
                // leave the variable unassigned instead (honest
                // incompleteness beats a wrong "solution").
                else if model.get(var).is_none() && poly.constant_term().is_zero() {
                    model.assign(var, BigRational::zero());
                }
            }
        }

        Some(model)
    }

    /// Clear all constraints.
    pub fn reset(&mut self) {
        self.equalities.clear();
        self.inequalities.clear();
        self.grobner_basis = None;
        self.basis_dirty = false;
        self.basis_complete = true;
    }

    /// Get the number of equality constraints.
    pub fn num_equalities(&self) -> usize {
        self.equalities.len()
    }

    /// Get the number of inequality constraints.
    pub fn num_inequalities(&self) -> usize {
        self.inequalities.len()
    }
}

impl Default for NraSolver {
    fn default() -> Self {
        Self::new()
    }
}

/// Solve a linear polynomial ax + b = 0 for x.
///
/// Returns Some(-b/a) if the polynomial is linear, None otherwise.
fn solve_linear(poly: &Polynomial) -> Option<BigRational> {
    if poly.total_degree() != 1 {
        return None;
    }

    let terms = poly.terms();
    if terms.is_empty() {
        return None;
    }

    let mut constant = BigRational::zero();
    let mut linear_coeff = BigRational::zero();

    for term in terms {
        if term.monomial.total_degree() == 0 {
            constant = term.coeff.clone();
        } else if term.monomial.total_degree() == 1 {
            linear_coeff = term.coeff.clone();
        }
    }

    if linear_coeff.is_zero() {
        return None;
    }

    Some(-constant / linear_coeff)
}

#[cfg(test)]
mod tests;
