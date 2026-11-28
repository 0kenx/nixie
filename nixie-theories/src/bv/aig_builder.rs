//! AIG-based BitVector circuit builder
//!
//! Provides a high-level API for building BitVector circuits using AIG representation,
//! which can then be efficiently converted to CNF for SAT solving.

use super::aig::{AigCircuit, AigEdge};
use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_sat::{Solver as SatSolver, Var};
use smallvec::SmallVec;

/// BitVector circuit builder using AIG representation
#[derive(Debug)]
pub struct AigBvBuilder {
    /// The underlying AIG circuit
    circuit: AigCircuit,
    /// Mapping from TermId to bit vectors (represented as AIG edges)
    term_to_bits: FxHashMap<TermId, SmallVec<[AigEdge; 32]>>,
    /// Mapping from AIG nodes to SAT variables (populated after to_cnf)
    node_to_var: Option<FxHashMap<super::aig::NodeId, Var>>,
}

impl Default for AigBvBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl AigBvBuilder {
    /// Create a new AIG-based BitVector builder
    #[must_use]
    pub fn new() -> Self {
        Self {
            circuit: AigCircuit::new(),
            term_to_bits: FxHashMap::default(),
            node_to_var: None,
        }
    }

    /// Create a new bit vector variable
    pub fn new_bv(&mut self, term: TermId, width: u32, prefix: &str) -> &[AigEdge] {
        // The entry is the lookup and the insertion in one: the inputs are
        // created only when `term` has no bits yet, and the bits returned are
        // the ones the map holds for `term`.
        let circuit = &mut self.circuit;
        self.term_to_bits.entry(term).or_insert_with(|| {
            let mut bits = SmallVec::new();
            for i in 0..width {
                let name = format!("{}_{}", prefix, i);
                let edge = circuit.new_input(name);
                bits.push(edge);
            }
            bits
        })
    }

    /// Get the bits for a term
    #[must_use]
    pub fn get_bits(&self, term: TermId) -> Option<&[AigEdge]> {
        self.term_to_bits.get(&term).map(|v| v.as_slice())
    }

    /// Assert equality: a = b (bitwise)
    pub fn assert_eq(&mut self, a: TermId, b: TermId) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());

            // For each bit: assert a[i] IFF b[i]
            for i in 0..bits_a.len() {
                let equiv = self.circuit.iff(bits_a[i], bits_b[i]);
                self.circuit.add_output(equiv);
            }
        }
    }

    /// Bitwise AND: result = a & b
    pub fn bv_and(&mut self, result: TermId, a: TermId, b: TermId, prefix: &str) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());
            let width = bits_a.len();

            let mut result_bits = SmallVec::new();
            for i in 0..width {
                let and_bit = self.circuit.and(bits_a[i], bits_b[i]);
                result_bits.push(and_bit);
            }

            self.term_to_bits.insert(result, result_bits);
        } else {
            // Create new bits if they don't exist
            let width = 32; // Default width
            self.new_bv(result, width, prefix);
        }
    }

    /// Bitwise OR: result = a | b
    pub fn bv_or(&mut self, result: TermId, a: TermId, b: TermId, prefix: &str) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());
            let width = bits_a.len();

            let mut result_bits = SmallVec::new();
            for i in 0..width {
                let or_bit = self.circuit.or(bits_a[i], bits_b[i]);
                result_bits.push(or_bit);
            }

            self.term_to_bits.insert(result, result_bits);
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// Bitwise XOR: result = a ^ b
    pub fn bv_xor(&mut self, result: TermId, a: TermId, b: TermId, prefix: &str) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());
            let width = bits_a.len();

            let mut result_bits = SmallVec::new();
            for i in 0..width {
                let xor_bit = self.circuit.xor(bits_a[i], bits_b[i]);
                result_bits.push(xor_bit);
            }

            self.term_to_bits.insert(result, result_bits);
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// Bitwise NOT: result = ~a
    pub fn bv_not(&mut self, result: TermId, a: TermId, prefix: &str) {
        if let Some(bits_a) = self.term_to_bits.get(&a).cloned() {
            let mut result_bits = SmallVec::new();
            for bit in bits_a {
                let not_bit = self.circuit.not(bit);
                result_bits.push(not_bit);
            }

            self.term_to_bits.insert(result, result_bits);
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// Assert constant value for a bit vector
    pub fn assert_const(&mut self, term: TermId, value: u64, width: u32) {
        let prefix = format!("const_{}", value);
        self.new_bv(term, width, &prefix);

        if let Some(bits) = self.term_to_bits.get(&term).cloned() {
            for (i, &bit) in bits.iter().enumerate().take(width as usize) {
                // u64 value: positions >= 64 are zero (see aig.rs's twin fix).
                let bit_value = i < 64 && ((value >> i) & 1) == 1;
                let constraint = if bit_value {
                    bit
                } else {
                    self.circuit.not(bit)
                };
                self.circuit.add_output(constraint);
            }
        }
    }

    /// Convert the AIG circuit to CNF and add to SAT solver
    pub fn to_cnf(&mut self, sat: &mut SatSolver) {
        let node_to_var = self.circuit.to_cnf(sat);
        self.node_to_var = Some(node_to_var);
    }

    /// Get the AIG circuit (for inspection/debugging)
    #[must_use]
    pub fn circuit(&self) -> &AigCircuit {
        &self.circuit
    }

    /// Get statistics about the circuit
    #[must_use]
    pub fn stats(&self) -> super::aig::AigStats {
        self.circuit.stats()
    }

    /// BitVector addition: result = a + b
    pub fn bv_add(&mut self, result: TermId, a: TermId, b: TermId, prefix: &str) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());

            let result_bits = self.circuit.ripple_carry_adder(&bits_a, &bits_b);
            self.term_to_bits.insert(result, result_bits.into());
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// BitVector negation (two's complement): result = -a
    pub fn bv_neg(&mut self, result: TermId, a: TermId, prefix: &str) {
        if let Some(bits_a) = self.term_to_bits.get(&a).cloned() {
            let result_bits = self.circuit.negate_bitvector(&bits_a);
            self.term_to_bits.insert(result, result_bits.into());
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// BitVector subtraction: result = a - b
    pub fn bv_sub(&mut self, result: TermId, a: TermId, b: TermId, prefix: &str) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            assert_eq!(bits_a.len(), bits_b.len());

            // a - b = a + (-b)
            let neg_b = self.circuit.negate_bitvector(&bits_b);
            let result_bits = self.circuit.ripple_carry_adder(&bits_a, &neg_b);
            self.term_to_bits.insert(result, result_bits.into());
        } else {
            let width = 32;
            self.new_bv(result, width, prefix);
        }
    }

    /// Assert unsigned less than: a < b
    pub fn assert_ult(&mut self, a: TermId, b: TermId) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            let lt = self.circuit.unsigned_less_than(&bits_a, &bits_b);
            self.circuit.add_output(lt);
        }
    }

    /// Assert disequality: a != b
    pub fn assert_neq(&mut self, a: TermId, b: TermId) {
        if let (Some(bits_a), Some(bits_b)) = (
            self.term_to_bits.get(&a).cloned(),
            self.term_to_bits.get(&b).cloned(),
        ) {
            let eq = self.circuit.equal(&bits_a, &bits_b);
            let neq = self.circuit.not(eq);
            self.circuit.add_output(neq);
        }
    }
}

#[cfg(test)]
mod tests;
