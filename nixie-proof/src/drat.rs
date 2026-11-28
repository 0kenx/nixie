//! DRAT proof format for SAT proofs.
//!
//! DRAT (Deletion Resolution Asymmetric Tautology) is the standard format
//! for SAT solver proofs, checkable by tools like `drat-trim`.
//!
//! ## Format
//!
//! DRAT proofs consist of a sequence of lines, each representing either:
//! - A clause addition (RAT clause)
//! - A clause deletion (marked with 'd')
//!
//! The proof demonstrates that the original formula is unsatisfiable by
//! deriving the empty clause.

use std::io::{self, Write};

/// A literal in DRAT format (signed integer, 0 is terminator)
pub type Lit = i32;

/// A clause in DRAT format
pub type Clause = Vec<Lit>;

/// A DRAT proof step
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DratStep {
    /// Add a clause (learned or derived)
    Add(Clause),
    /// Delete a clause
    Delete(Clause),
}

/// DRAT proof writer
///
/// Records proof steps and can output in text or binary format.
#[derive(Debug, Default)]
pub struct DratProof {
    /// Proof steps
    steps: Vec<DratStep>,
    /// Whether to use binary format
    binary: bool,
}

impl DratProof {
    /// Create a new DRAT proof writer (text format)
    #[must_use]
    pub fn new() -> Self {
        Self {
            steps: Vec::new(),
            binary: false,
        }
    }

    /// Create a new DRAT proof writer (binary format)
    #[must_use]
    pub fn binary() -> Self {
        Self {
            steps: Vec::new(),
            binary: true,
        }
    }

    /// Add a clause to the proof
    pub fn add_clause(&mut self, clause: impl Into<Clause>) {
        self.steps.push(DratStep::Add(clause.into()));
    }

    /// Delete a clause from the proof
    pub fn delete_clause(&mut self, clause: impl Into<Clause>) {
        self.steps.push(DratStep::Delete(clause.into()));
    }

    /// Get the number of proof steps
    #[must_use]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// Check if the proof is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Get the proof steps
    #[must_use]
    pub fn steps(&self) -> &[DratStep] {
        &self.steps
    }

    /// Clear all proof steps
    pub fn clear(&mut self) {
        self.steps.clear();
    }

    /// Write the proof in text format
    pub fn write_text<W: Write>(&self, mut writer: W) -> io::Result<()> {
        for step in &self.steps {
            match step {
                DratStep::Add(clause) => {
                    for &lit in clause {
                        write!(writer, "{} ", lit)?;
                    }
                    writeln!(writer, "0")?;
                }
                DratStep::Delete(clause) => {
                    write!(writer, "d ")?;
                    for &lit in clause {
                        write!(writer, "{} ", lit)?;
                    }
                    writeln!(writer, "0")?;
                }
            }
        }
        Ok(())
    }

    /// Write the proof in binary format
    ///
    /// Binary DRAT format uses:
    /// - 'a' (0x61) prefix for additions
    /// - 'd' (0x64) prefix for deletions
    /// - Variable-length encoding for literals (similar to LEB128)
    pub fn write_binary<W: Write>(&self, mut writer: W) -> io::Result<()> {
        for step in &self.steps {
            match step {
                DratStep::Add(clause) => {
                    writer.write_all(b"a")?;
                    for &lit in clause {
                        self.write_lit_binary(&mut writer, lit)?;
                    }
                    self.write_lit_binary(&mut writer, 0)?;
                }
                DratStep::Delete(clause) => {
                    writer.write_all(b"d")?;
                    for &lit in clause {
                        self.write_lit_binary(&mut writer, lit)?;
                    }
                    self.write_lit_binary(&mut writer, 0)?;
                }
            }
        }
        Ok(())
    }

    /// Write a literal in binary format (variable-length encoding)
    fn write_lit_binary<W: Write>(&self, writer: &mut W, lit: Lit) -> io::Result<()> {
        // Convert signed literal to unsigned
        // lit > 0: 2*lit
        // lit < 0: 2*(-lit) + 1
        // lit = 0: 0 (terminator)
        let value = if lit == 0 {
            0u64
        } else if lit > 0 {
            (lit as u64) << 1
        } else {
            (((-lit) as u64) << 1) | 1
        };

        // Variable-length encoding
        let mut val = value;
        loop {
            let byte = (val & 0x7f) as u8;
            val >>= 7;
            if val == 0 {
                writer.write_all(&[byte])?;
                break;
            } else {
                writer.write_all(&[byte | 0x80])?;
            }
        }
        Ok(())
    }

    /// Write the proof in the configured format
    pub fn write<W: Write>(&self, writer: W) -> io::Result<()> {
        if self.binary {
            self.write_binary(writer)
        } else {
            self.write_text(writer)
        }
    }

    /// Convert to string (text format)
    ///
    /// The text is the same as [`Self::write_text`] produces; it is built
    /// directly into a `String`, so no I/O or UTF-8 conversion step is involved.
    #[must_use]
    #[allow(
        clippy::inherent_to_string,
        reason = "the `to_*` name returns a structured type, not the `Display` text `to_string` would suggest"
    )]
    pub fn to_string(&self) -> String {
        let mut out = String::new();
        for step in &self.steps {
            let clause = match step {
                DratStep::Add(clause) => clause,
                DratStep::Delete(clause) => {
                    out.push_str("d ");
                    clause
                }
            };
            for &lit in clause {
                out.push_str(&lit.to_string());
                out.push(' ');
            }
            out.push_str("0\n");
        }
        out
    }
}

/// Trait for SAT solvers that can produce DRAT proofs
pub trait DratProofProducer {
    /// Enable DRAT proof production
    fn enable_proof(&mut self);

    /// Disable DRAT proof production
    fn disable_proof(&mut self);

    /// Get the DRAT proof (if available)
    fn get_proof(&self) -> Option<&DratProof>;

    /// Take the DRAT proof, leaving None
    fn take_proof(&mut self) -> Option<DratProof>;
}

#[cfg(test)]
mod tests;
