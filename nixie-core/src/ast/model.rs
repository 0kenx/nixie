//! Model representation for satisfying assignments
//!
//! A model represents a satisfying assignment for a set of assertions.
//! It maps variables to concrete values and provides function interpretations.

use crate::ast::TermId;
use crate::prelude::*;
use crate::sort::SortId;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::One;

/// A model represents a satisfying assignment
#[derive(Debug, Clone)]
pub struct Model {
    /// Variable assignments: maps variable TermId to its value
    assignments: FxHashMap<TermId, ModelValue>,
    /// Function interpretations
    functions: FxHashMap<crate::interner::Spur, FunctionInterpretation>,
}

/// A value in a model
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelValue {
    /// Boolean value
    Bool(bool),
    /// Integer value
    Int(BigInt),
    /// Real value
    Real(BigRational),
    /// BitVector value
    ///
    /// The payload is an arbitrary-precision unsigned integer so that
    /// bit-vectors wider than 64 bits (`(_ BitVec 128)` and beyond) are
    /// representable losslessly. It is always the *unsigned* reading of the
    /// bit pattern, i.e. in `0 .. 2^width`; use
    /// [`ModelValue::from_bitvec_int`] to build one from a possibly-negative
    /// or out-of-range mathematical integer.
    BitVec {
        /// The bitvector value, as the unsigned reading of its bit pattern
        value: BigUint,
        /// The bitvector width in bits
        width: u32,
    },
    /// Uninterpreted constant (for sorts without concrete values)
    Uninterpreted {
        /// The sort of the uninterpreted value
        sort: SortId,
        /// Unique identifier for this uninterpreted value
        id: u64,
    },
    /// A prime-field element: its residue in `[0, p)` and its field. Exact
    /// (`BigInt`) – the ZK moduli are 254 bits wide, and this value feeds
    /// the certified-mode evaluator, where a fixed-width payload would
    /// truncate the very values being certified.
    FiniteField {
        /// The element's residue in `[0, p)`.
        value: BigInt,
        /// The field.
        field: crate::sort::field::FieldId,
    },
}

/// The all-ones mask of a `width`-bit vector, i.e. `2^width - 1`
///
/// `width == 0` denotes the degenerate empty bit pattern whose only value is
/// zero; callers that must reject that sort (it is not a legal SMT-LIB
/// bit-vector sort) check the width themselves rather than reading a zero
/// mask as an error signal.
#[must_use]
pub(crate) fn bitvec_mask(width: u32) -> BigUint {
    (BigUint::one() << width) - BigUint::one()
}

impl ModelValue {
    /// Build a bit-vector value from a mathematical integer
    ///
    /// `value` is reduced modulo `2^width`, the standard SMT-LIB bit-vector
    /// reading, which also gives a negative integer its two's-complement bit
    /// pattern. The result is exact for every width – nothing is truncated to
    /// 64 bits.
    #[must_use]
    pub fn from_bitvec_int(value: &BigInt, width: u32) -> Self {
        let modulus = BigInt::from(bitvec_mask(width)) + BigInt::one();
        let reduced = value.mod_floor(&modulus);
        // `mod_floor` by a positive modulus is non-negative, so discarding
        // the sign from `into_parts` is exact – no fallible conversion whose
        // failure branch would need an invented fallback value.
        Self::BitVec {
            value: reduced.into_parts().1,
            width,
        }
    }

    /// Build a bit-vector value from an unsigned bit pattern
    ///
    /// `value` is reduced modulo `2^width` so the payload is always the
    /// canonical unsigned reading of a `width`-bit vector.
    #[must_use]
    pub fn from_bitvec_bits(value: BigUint, width: u32) -> Self {
        Self::BitVec {
            value: value & bitvec_mask(width),
            width,
        }
    }

    /// The bit pattern and width of a bit-vector value, or `None` for any
    /// other kind of value
    #[must_use]
    pub fn as_bitvec(&self) -> Option<(&BigUint, u32)> {
        match self {
            ModelValue::BitVec { value, width } => Some((value, *width)),
            ModelValue::Bool(_)
            | ModelValue::Int(_)
            | ModelValue::Real(_)
            | ModelValue::Uninterpreted { .. }
            | ModelValue::FiniteField { .. } => None,
        }
    }
}

/// Function interpretation in a model
#[derive(Debug, Clone)]
pub struct FunctionInterpretation {
    /// Explicit function table: maps argument tuples to results
    table: Vec<(Vec<ModelValue>, ModelValue)>,
    /// Default value for arguments not in the table
    default: Option<ModelValue>,
}

impl Model {
    /// Create an empty model
    #[must_use]
    pub fn new() -> Self {
        Self {
            assignments: FxHashMap::default(),
            functions: FxHashMap::default(),
        }
    }

    /// Assign a boolean value to a variable
    pub fn assign_bool(&mut self, var: TermId, value: bool) {
        self.assignments.insert(var, ModelValue::Bool(value));
    }

    /// Assign an integer value to a variable
    pub fn assign_int(&mut self, var: TermId, value: BigInt) {
        self.assignments.insert(var, ModelValue::Int(value));
    }

    /// Assign a real value to a variable
    pub fn assign_real(&mut self, var: TermId, value: BigRational) {
        self.assignments.insert(var, ModelValue::Real(value));
    }

    /// Assign a bitvector value to a variable from a `u64` bit pattern
    ///
    /// This is the convenience path for the common case of a width that fits
    /// in a machine word; [`Model::assign_bitvec_big`] takes an arbitrary
    /// precision bit pattern for wider sorts. `value` is interpreted as an
    /// unsigned bit pattern and reduced modulo `2^width`, so the stored value
    /// is always the canonical unsigned reading of a `width`-bit vector.
    pub fn assign_bitvec(&mut self, var: TermId, value: u64, width: u32) {
        self.assign_bitvec_big(var, BigUint::from(value), width);
    }

    /// Assign a bitvector value of arbitrary width to a variable
    ///
    /// `value` is interpreted as an unsigned bit pattern and reduced modulo
    /// `2^width`.
    pub fn assign_bitvec_big(&mut self, var: TermId, value: BigUint, width: u32) {
        self.assignments
            .insert(var, ModelValue::from_bitvec_bits(value, width));
    }

    /// Assign a finite-field value (residue in `[0, p)` + field).
    pub fn assign_ff(&mut self, var: TermId, value: BigInt, field: crate::sort::field::FieldId) {
        self.assignments
            .insert(var, ModelValue::FiniteField { value, field });
    }

    /// Assign an uninterpreted value to a variable
    pub fn assign_uninterpreted(&mut self, var: TermId, sort: SortId, id: u64) {
        self.assignments
            .insert(var, ModelValue::Uninterpreted { sort, id });
    }

    /// Get the value assigned to a variable
    #[must_use]
    pub fn get_assignment(&self, var: TermId) -> Option<&ModelValue> {
        self.assignments.get(&var)
    }

    /// Add a function interpretation
    pub fn add_function(&mut self, name: crate::interner::Spur, interp: FunctionInterpretation) {
        self.functions.insert(name, interp);
    }

    /// Get a function interpretation
    #[must_use]
    #[cfg(test)]
    pub(crate) fn get_function(
        &self,
        name: crate::interner::Spur,
    ) -> Option<&FunctionInterpretation> {
        self.functions.get(&name)
    }

    /// Evaluate a function application
    #[must_use]
    #[cfg(test)]
    pub(crate) fn eval_function(
        &self,
        name: crate::interner::Spur,
        args: &[ModelValue],
    ) -> Option<ModelValue> {
        let func = self.functions.get(&name)?;
        func.eval(args)
    }

    /// Check if the model is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.assignments.is_empty() && self.functions.is_empty()
    }

    /// Get the number of variable assignments
    #[must_use]
    pub fn num_assignments(&self) -> usize {
        self.assignments.len()
    }

    /// Get the number of function interpretations
    #[must_use]
    #[cfg(test)]
    pub(crate) fn num_functions(&self) -> usize {
        self.functions.len()
    }

    /// Iterate over all variable assignments
    pub fn assignments(&self) -> impl Iterator<Item = (&TermId, &ModelValue)> {
        self.assignments.iter()
    }

    /// Iterate over all function interpretations
    pub fn functions(
        &self,
    ) -> impl Iterator<Item = (&crate::interner::Spur, &FunctionInterpretation)> {
        self.functions.iter()
    }
}

impl Default for Model {
    fn default() -> Self {
        Self::new()
    }
}

impl FunctionInterpretation {
    /// Create a new function interpretation
    #[must_use]
    pub fn new() -> Self {
        Self {
            table: Vec::new(),
            default: None,
        }
    }

    /// Create a function interpretation with a default value
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_default(default: ModelValue) -> Self {
        Self {
            table: Vec::new(),
            default: Some(default),
        }
    }

    /// Add an entry to the function table
    pub fn add_entry(&mut self, args: Vec<ModelValue>, result: ModelValue) {
        self.table.push((args, result));
    }

    /// Set the default value
    pub fn set_default(&mut self, default: ModelValue) {
        self.default = Some(default);
    }

    /// Evaluate the function for given arguments
    #[must_use]
    pub fn eval(&self, args: &[ModelValue]) -> Option<ModelValue> {
        // Search the explicit table first
        for (table_args, result) in &self.table {
            if table_args.as_slice() == args {
                return Some(result.clone());
            }
        }
        // Fall back to default value
        self.default.clone()
    }

    /// Get the function table
    #[must_use]
    pub fn table(&self) -> &[(Vec<ModelValue>, ModelValue)] {
        &self.table
    }

    /// Get the default value
    #[must_use]
    pub fn default_value(&self) -> Option<&ModelValue> {
        self.default.as_ref()
    }
}

impl Default for FunctionInterpretation {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Display for ModelValue {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ModelValue::Bool(b) => write!(f, "{}", b),
            ModelValue::Int(n) => write!(f, "{}", n),
            ModelValue::Real(r) => write!(f, "{}", r),
            ModelValue::BitVec { value, width } => {
                // `BigUint`'s `Binary` impl routes through `pad_integral`, so
                // the zero-padding is applied at the full declared width even
                // when that exceeds 64 bits.
                write!(f, "#b{:0width$b}", value, width = *width as usize)
            }
            ModelValue::Uninterpreted { sort, id } => write!(f, "uninterp!{:?}!{}", sort, id),
            // The modulus lives in the sort manager's FieldTable, not on
            // the value; the exact SMT-LIB literal is rendered by the
            // printers where the table is in reach.
            ModelValue::FiniteField { value, field } => {
                write!(f, "#f{value}m(field {})", field.raw())
            }
        }
    }
}

#[cfg(test)]
mod tests;
