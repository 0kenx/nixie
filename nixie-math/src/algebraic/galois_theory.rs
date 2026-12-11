//! Galois Theory Basics for Polynomial Root Analysis.
//!
//! Provides fundamental Galois theory operations needed for understanding
//! polynomial splitting fields and solvability by radicals.

use super::field_extension::ExtensionId;
use crate::prelude::*;
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Represents an automorphism of a field extension.
///
/// An automorphism σ: K → K fixes the base field and permutes roots.
#[derive(Clone, Debug)]
pub struct Automorphism {
    /// Maps each generator index to its image under the automorphism
    pub root_permutation: Vec<usize>,
    /// Extension this automorphism belongs to
    pub extension_id: ExtensionId,
}

/// The Galois group of a field extension.
///
/// Group of automorphisms that fix the base field.
#[derive(Clone, Debug)]
#[cfg(test)]
pub(crate) struct GaloisGroup {
    /// All automorphisms in the group
    pub elements: Vec<Automorphism>,
    /// Multiplication table (composition of automorphisms)
    mult_table: HashMap<(usize, usize), usize>,
    /// Extension this group corresponds to
    pub extension_id: ExtensionId,
}

#[cfg(test)]
impl GaloisGroup {
    /// Create a new Galois group.
    #[cfg(test)]
    pub fn new(extension_id: ExtensionId) -> Self {
        Self {
            elements: Vec::new(),
            mult_table: HashMap::new(),
            extension_id,
        }
    }

    /// Add an automorphism to the group.
    #[cfg(test)]
    pub(crate) fn add_automorphism(&mut self, aut: Automorphism) {
        self.elements.push(aut);
    }

    /// Compute the group order (number of elements).
    #[cfg(test)]
    pub fn order(&self) -> usize {
        self.elements.len()
    }

    /// Compute the composition of two automorphisms.
    #[cfg(test)]
    pub fn compose(&mut self, i: usize, j: usize) -> Option<usize> {
        // Check cache
        if let Some(&k) = self.mult_table.get(&(i, j)) {
            return Some(k);
        }

        if i >= self.elements.len() || j >= self.elements.len() {
            return None;
        }

        // Compose: first apply j, then apply i
        let sigma_i = &self.elements[i];
        let sigma_j = &self.elements[j];

        let mut composed_perm = vec![0; sigma_j.root_permutation.len()];
        for (idx, &target) in sigma_j.root_permutation.iter().enumerate() {
            composed_perm[idx] = sigma_i
                .root_permutation
                .get(target)
                .copied()
                .unwrap_or(target);
        }

        // Find or create this automorphism
        let composed = Automorphism {
            root_permutation: composed_perm,
            extension_id: self.extension_id,
        };

        // Check if this automorphism already exists
        for (k, aut) in self.elements.iter().enumerate() {
            if aut.root_permutation == composed.root_permutation {
                self.mult_table.insert((i, j), k);
                return Some(k);
            }
        }

        // Add new automorphism
        let k = self.elements.len();
        self.elements.push(composed);
        self.mult_table.insert((i, j), k);
        Some(k)
    }

    /// Check if the group is abelian (commutative).
    #[cfg(test)]
    pub(crate) fn is_abelian(&mut self) -> bool {
        for i in 0..self.elements.len() {
            for j in 0..self.elements.len() {
                let ij = self.compose(i, j);
                let ji = self.compose(j, i);

                if ij != ji {
                    return false;
                }
            }
        }
        true
    }
}

/// Polynomial discriminant computation.
///
/// The discriminant determines if a polynomial has repeated roots.
pub struct Discriminant;

impl Discriminant {
    /// Compute the discriminant of a polynomial.
    ///
    /// For a polynomial of degree n with roots r₁, ..., rₙ:
    /// disc(f) = ∏ᵢ<ⱼ (rᵢ - rⱼ)²
    ///
    /// Returns None for constant polynomials.
    pub fn compute(poly: &[BigRational]) -> Option<BigRational> {
        if poly.len() <= 1 {
            return None;
        }

        // Use resultant-based formula: disc(f) = (-1)^(n(n-1)/2) * res(f, f') / a_n
        let derivative = Self::derivative(poly);
        let resultant = Self::resultant(poly, &derivative)?;

        let n = poly.len() - 1;
        let sign_factor = if (n * (n - 1) / 2).is_multiple_of(2) {
            BigRational::one()
        } else {
            -BigRational::one()
        };

        let leading_coeff = poly.last()?;

        Some(sign_factor * resultant / leading_coeff)
    }

    /// Compute the derivative of a polynomial.
    fn derivative(poly: &[BigRational]) -> Vec<BigRational> {
        if poly.len() <= 1 {
            return vec![BigRational::zero()];
        }

        let mut deriv = Vec::with_capacity(poly.len() - 1);
        for (i, coeff) in poly.iter().enumerate().skip(1) {
            deriv.push(coeff * &BigRational::from_integer((i as i32).into()));
        }

        deriv
    }

    /// Compute the resultant of two polynomials using Sylvester matrix.
    fn resultant(f: &[BigRational], g: &[BigRational]) -> Option<BigRational> {
        let m = f.len().checked_sub(1)?;
        let n = g.len().checked_sub(1)?;

        if m == 0 || n == 0 {
            return Some(BigRational::one());
        }

        // Build Sylvester matrix
        let size = m + n;
        let mut matrix = vec![vec![BigRational::zero(); size]; size];

        // Fill first n rows with shifted copies of f
        for i in 0..n {
            for (j, coeff) in f.iter().enumerate() {
                matrix[i][i + j] = coeff.clone();
            }
        }

        // Fill last m rows with shifted copies of g
        for i in 0..m {
            for (j, coeff) in g.iter().enumerate() {
                matrix[n + i][i + j] = coeff.clone();
            }
        }

        // Compute determinant
        Self::determinant(&matrix)
    }

    /// Compute the determinant of a square matrix by Gaussian elimination
    /// with partial (first-nonzero) pivoting.
    ///
    /// `None` means the input is not square – a shape check, never a
    /// give-up: the elimination is exact over `BigRational`, so the result
    /// is always the true determinant.
    ///
    /// This replaces a recursive Laplace cofactor expansion, which was
    /// **O(n!)** in time and allocated a fresh `Vec<Vec<BigRational>>`
    /// minor at every one of its n levels. The callers here are Sylvester
    /// resultant matrices whose dimension is twice the polynomial degree,
    /// so a degree-10 input meant n = 20 and 20! ≈ 2.4·10¹⁸ cofactor terms
    /// – a permanent hang on ordinary input. Elimination is O(n³) and
    /// iterative, so neither the time nor the stack is a concern.
    fn determinant(matrix: &[Vec<BigRational>]) -> Option<BigRational> {
        let n = matrix.len();
        if n == 0 || matrix.iter().any(|row| row.len() != n) {
            return None;
        }

        if n == 1 {
            return Some(matrix[0][0].clone());
        }

        if n == 2 {
            let det = &matrix[0][0] * &matrix[1][1] - &matrix[0][1] * &matrix[1][0];
            return Some(det);
        }

        let mut work: Vec<Vec<BigRational>> = matrix.to_vec();
        let mut det = BigRational::one();

        for col in 0..n {
            // Find a pivot in this column at or below the diagonal.
            let Some(pivot_row) = (col..n).find(|&row| !work[row][col].is_zero()) else {
                // An all-zero column below the diagonal means the rows are
                // linearly dependent: the determinant is exactly zero.
                return Some(BigRational::zero());
            };

            if pivot_row != col {
                work.swap(pivot_row, col);
                det = -det;
            }

            let pivot = work[col][col].clone();
            det *= &pivot;

            for row in (col + 1)..n {
                if work[row][col].is_zero() {
                    continue;
                }
                let factor = &work[row][col] / &pivot;
                // `col < row`, so the pivot row and the target row are in
                // the two halves of this split and can be borrowed at once.
                let (above, from_row) = work.split_at_mut(row);
                let (Some(pivot_row), Some(target)) = (above.get(col), from_row.first_mut()) else {
                    continue;
                };
                for (cell, pivot_cell) in target
                    .iter_mut()
                    .zip(pivot_row.iter())
                    .skip(col)
                    .take(n - col)
                {
                    *cell -= &factor * pivot_cell;
                }
            }
        }

        Some(det)
    }
}

/// Galois group computation for specific polynomial types.
#[cfg(test)]
pub(crate) struct GaloisComputation;

#[cfg(test)]
impl GaloisComputation {
    /// Compute Galois group for a quadratic polynomial ax² + bx + c.
    #[cfg(test)]
    pub(crate) fn quadratic_galois_group(
        a: &BigRational,
        b: &BigRational,
        c: &BigRational,
    ) -> Option<GaloisGroup> {
        // Discriminant Δ = b² - 4ac
        let disc = b * b - &(BigRational::from_integer(4_i32.into()) * a * c);

        // If discriminant is a perfect square, Galois group is trivial
        // Otherwise, it's ℤ/2ℤ (order 2)

        let mut group = GaloisGroup::new(ExtensionId(0));

        // Identity automorphism
        group.add_automorphism(Automorphism {
            root_permutation: vec![0, 1], // maps r₀ → r₀, r₁ → r₁
            extension_id: ExtensionId(0),
        });

        // If discriminant is not a perfect square, add swap automorphism
        if !Self::is_perfect_square(&disc) {
            group.add_automorphism(Automorphism {
                root_permutation: vec![1, 0], // maps r₀ → r₁, r₁ → r₀
                extension_id: ExtensionId(0),
            });
        }

        Some(group)
    }

    /// Check if a rational number is a perfect square.
    #[cfg(test)]
    fn is_perfect_square(r: &BigRational) -> bool {
        // Check if both numerator and denominator are perfect squares
        let numer = r.numer();
        let denom = r.denom();

        Self::is_perfect_square_int(numer) && Self::is_perfect_square_int(denom)
    }

    /// Check if a BigInt is a perfect square.
    #[cfg(test)]
    fn is_perfect_square_int(n: &num_bigint::BigInt) -> bool {
        if n.sign() == num_bigint::Sign::Minus {
            return false;
        }

        let sqrt = n.sqrt();
        &(&sqrt * &sqrt) == n
    }
}

#[cfg(test)]
mod tests;
