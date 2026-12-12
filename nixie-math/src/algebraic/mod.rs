//! Algebraic Numbers.
//!
//! Support for algebraic numbers represented as roots of polynomials.
//! Essential for CAD (Cylindrical Algebraic Decomposition) and
//! non-linear real arithmetic.

pub(crate) mod field_extension;
pub(crate) mod galois_theory;
pub mod number;

pub use field_extension::ExtensionId;
pub use galois_theory::{Automorphism, Discriminant};
pub use number::{AlgebraicNumber, AlgebraicNumberError};
