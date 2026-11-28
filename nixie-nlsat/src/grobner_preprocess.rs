// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired (candidate for a
// future feature flag). Groebner-basis simplification is sound only on the
// equational (p=0) subset of atoms; applying it to inequalities is unsound, and
// it spawns background threads that outlive their timeout. Needs equational
// scoping + resource control before wiring.
//! Gröbner Basis Preprocessing for NLSAT.
//!
//! This module implements Gröbner basis-based preprocessing for polynomial systems
//! before CAD (Cylindrical Algebraic Decomposition). The key idea is to simplify
//! polynomial ideals using Gröbner basis computation, which can:
//!
//! 1. Reduce the number of polynomials in the system
//! 2. Lower polynomial degrees
//! 3. Detect inconsistencies early (e.g., 1 in the ideal)
//! 4. Extract variable bounds from the ideal
//! 5. Simplify multi-variable constraints
//!
//! This preprocessing can significantly improve CAD performance by reducing the
//! complexity of the projection phase.
//!
//! Reference:
//! - Z3's `nlsat/nlsat_solver.cpp` preprocessing strategies
//! - Buchberger's algorithm and its applications in SMT
//! - Cox, Little, O'Shea: "Ideals, Varieties, and Algorithms"

#[cfg(test)]
mod tests;
