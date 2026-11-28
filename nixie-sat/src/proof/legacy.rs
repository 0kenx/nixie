//! DRAT and LRAT proof generation for SAT solving
//!
//! DRAT (Deletion Resolution Asymmetric Tautology) is a proof format
//! that allows verification of UNSAT results from SAT solvers.
//!
//! LRAT (Labelled Resolution Asymmetric Tautology) is an extension of DRAT
//! that includes clause IDs and resolution hints for more efficient verification.

use crate::literal::Lit;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

/// DRAT proof emitter, parameterized over the underlying writer `W`.
///
/// Defaults to `BufWriter<File>` so existing callers using the bare
/// `DratWriter` type and the `enable(&path)` API see exactly the same
/// behavior as before; in-memory capture via `enable_writer` chooses
/// a different `W` (e.g. `Cursor<Vec<u8>>`).
///
/// `Debug` is derived so its output for `DratWriter<BufWriter<File>>`
/// – the upstream form – is byte-identical to pre-fork.
#[derive(Debug)]
pub struct DratWriter<W: Write + Send = BufWriter<File>> {
    writer: Option<W>,
    /// Whether proof logging is enabled
    enabled: bool,
}

impl DratWriter<BufWriter<File>> {
    /// Create a new DRAT proof logger (disabled). Defaults to the
    /// `BufWriter<File>` writer type so existing call sites
    /// `DratWriter::new()` (no annotation) compile and infer
    /// identically to upstream. To capture the proof in memory,
    /// build a typed instance via [`DratWriter::<W>::with_writer`].
    pub fn new() -> Self {
        Self {
            writer: None,
            enabled: false,
        }
    }

    /// Enable proof logging to a file.
    ///
    /// Internally wraps the file in a `BufWriter` exactly as before;
    /// no observable change in output bytes.
    pub fn enable(&mut self, path: impl AsRef<Path>) -> std::io::Result<()> {
        let file = File::create(path)?;
        self.writer = Some(BufWriter::new(file));
        self.enabled = true;
        Ok(())
    }
}

impl<W: Write + Send> DratWriter<W> {
    /// Construct a proof logger pre-configured with `w` as the
    /// writer sink. Equivalent to `let mut p = DratWriter::new();
    /// p.enable_writer(w);` but works for arbitrary `W` without
    /// requiring the default `BufWriter<File>` first.
    pub fn with_writer(w: W) -> Self {
        Self {
            writer: Some(w),
            enabled: true,
        }
    }

    /// Enable proof logging to an arbitrary writer sink.
    ///
    /// Mirrors [`DratWriter::enable`] but writes to the provided sink instead of
    /// opening a file. For any equivalent sequence of clauses the
    /// byte stream is identical; pass `Cursor<Vec<u8>>` to capture
    /// the DRAT proof in memory.
    ///
    /// The caller controls buffering – wrap in `BufWriter` to match
    /// `enable(&path)`'s buffering exactly.
    pub fn enable_writer(&mut self, w: W) -> std::io::Result<()> {
        self.writer = Some(w);
        self.enabled = true;
        Ok(())
    }

    /// Disable proof logging
    pub fn disable(&mut self) {
        self.enabled = false;
        if let Some(mut writer) = self.writer.take() {
            let _ = writer.flush();
        }
    }

    /// Check if proof logging is enabled
    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    /// Log clause addition
    pub fn add_clause(&mut self, lits: &[Lit]) -> std::io::Result<()> {
        if !self.enabled {
            return Ok(());
        }

        if let Some(writer) = &mut self.writer {
            // Write literals in DIMACS format
            for &lit in lits {
                write!(writer, "{} ", lit.to_dimacs())?;
            }
            writeln!(writer, "0")?;
        }

        Ok(())
    }

    /// Log clause deletion
    pub fn delete_clause(&mut self, lits: &[Lit]) -> std::io::Result<()> {
        if !self.enabled {
            return Ok(());
        }

        if let Some(writer) = &mut self.writer {
            // Deletion is marked with 'd' prefix
            write!(writer, "d ")?;
            for &lit in lits {
                write!(writer, "{} ", lit.to_dimacs())?;
            }
            writeln!(writer, "0")?;
        }

        Ok(())
    }

    /// Flush the proof to disk
    pub fn flush(&mut self) -> std::io::Result<()> {
        if let Some(writer) = &mut self.writer {
            writer.flush()?;
        }
        Ok(())
    }
}

/// Default specialized on the file-backed form so source-compat is
/// preserved for callers that rely on `DratWriter::default()`. Other
/// `W` use [`DratWriter::with_writer`] instead.
impl Default for DratWriter<BufWriter<File>> {
    fn default() -> Self {
        Self::new()
    }
}

impl<W: Write + Send> Drop for DratWriter<W> {
    fn drop(&mut self) {
        let _ = self.flush();
    }
}

/// LRAT proof emitter, parameterized over the underlying writer `W`.
///
/// Mirrors [`DratWriter`] – defaults to `BufWriter<File>` so existing
/// callers see no change; pass a different `W` to capture in memory.
///
/// `Debug` is derived so its output for `LratWriter<BufWriter<File>>`
/// – the upstream form – is byte-identical to pre-fork.
#[derive(Debug)]
pub struct LratWriter<W: Write + Send = BufWriter<File>> {
    writer: Option<W>,
    /// Whether proof logging is enabled
    enabled: bool,
    /// Next clause ID to assign
    next_id: u64,
}

impl LratWriter<BufWriter<File>> {
    /// Create a new LRAT proof logger (disabled). Default-typed for
    /// source compatibility – see [`DratWriter::new`].
    pub fn new() -> Self {
        Self {
            writer: None,
            enabled: false,
            next_id: 1,
        }
    }

    /// Enable proof logging to a file.
    ///
    /// Internally wraps the file in a `BufWriter` exactly as before;
    /// no observable change in output bytes.
    pub fn enable(&mut self, path: impl AsRef<Path>) -> std::io::Result<()> {
        let file = File::create(path)?;
        self.writer = Some(BufWriter::new(file));
        self.enabled = true;
        Ok(())
    }
}

impl<W: Write + Send> LratWriter<W> {
    /// Construct an LRAT logger pre-configured with `w`.
    pub fn with_writer(w: W) -> Self {
        Self {
            writer: Some(w),
            enabled: true,
            next_id: 1,
        }
    }

    /// Enable proof logging to an arbitrary writer sink. See
    /// [`DratWriter::enable_writer`] for the in-memory capture
    /// pattern.
    pub fn enable_writer(&mut self, w: W) -> std::io::Result<()> {
        self.writer = Some(w);
        self.enabled = true;
        Ok(())
    }

    /// Disable proof logging
    pub fn disable(&mut self) {
        self.enabled = false;
        if let Some(mut writer) = self.writer.take() {
            let _ = writer.flush();
        }
    }

    /// Check if proof logging is enabled
    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    /// Log clause addition with hints
    ///
    /// # Arguments
    /// * `lits` - The literals in the clause
    /// * `hints` - Clause IDs used in the derivation (for RAT checking)
    ///
    /// # Returns
    /// The ID assigned to this clause
    pub fn add_clause(&mut self, lits: &[Lit], hints: &[u64]) -> std::io::Result<u64> {
        if !self.enabled {
            let id = self.next_id;
            self.next_id += 1;
            return Ok(id);
        }

        let clause_id = self.next_id;
        self.next_id += 1;

        if let Some(writer) = &mut self.writer {
            // LRAT addition line: `<id> <lits> 0 <hints> 0`.
            //
            // The hint section is a mandatory part of every LRAT *addition* line
            // and MUST always be terminated by a trailing `0`, even when there are
            // no hints. Emitting a hint-less line (`<id> <lits> 0`) – as the
            // previous implementation did for original clauses and any clause
            // added with an empty hint slice – produces a line with a single `0`
            // terminator, which LRAT checkers parse as "literals continue" and
            // then choke on the missing second `0`. Writing the second `0`
            // unconditionally yields the well-formed `<id> <lits> 0 0` for the
            // empty-hint case.
            write!(writer, "{} ", clause_id)?;

            // Write literals, then their terminating `0`.
            for &lit in lits {
                write!(writer, "{} ", lit.to_dimacs())?;
            }
            write!(writer, "0 ")?;

            // Write hints (possibly none) followed by the mandatory terminating `0`.
            for &hint in hints {
                write!(writer, "{} ", hint)?;
            }
            writeln!(writer, "0")?;
        }

        Ok(clause_id)
    }

    /// Log original clause (from input formula)
    ///
    /// Original clauses are added with their sequential IDs
    pub fn add_original_clause(&mut self, lits: &[Lit]) -> std::io::Result<u64> {
        self.add_clause(lits, &[])
    }

    /// Log clause deletion
    ///
    /// # Arguments
    /// * `clause_id` - The ID of the clause to delete
    pub fn delete_clause(&mut self, clause_id: u64) -> std::io::Result<()> {
        if !self.enabled {
            return Ok(());
        }

        if let Some(writer) = &mut self.writer {
            // LRAT deletion line: `<id> d <clause_ids> 0`.
            //
            // Per the LRAT format spec the leading index of a deletion line is the
            // id of the *most recently added* clause, and a deletion line does NOT
            // introduce a new clause id. The previous implementation wrote
            // `self.next_id` and then incremented it, which both mis-tagged the
            // line (using a not-yet-assigned id) and burned a fresh id – so the
            // next genuine `add_clause` skipped an id, desynchronising every
            // subsequent hint reference and breaking LRAT checkers. Use the last
            // assigned id (`next_id - 1`) and leave `next_id` untouched.
            let last_added_id = self.next_id.saturating_sub(1);
            writeln!(writer, "{} d {} 0", last_added_id, clause_id)?;
        }

        Ok(())
    }

    /// Log the empty clause (proof of UNSAT)
    pub fn add_empty_clause(&mut self, hints: &[u64]) -> std::io::Result<u64> {
        self.add_clause(&[], hints)
    }

    /// Flush the proof to disk
    pub fn flush(&mut self) -> std::io::Result<()> {
        if let Some(writer) = &mut self.writer {
            writer.flush()?;
        }
        Ok(())
    }

    /// Get the next clause ID that will be assigned
    pub fn next_id(&self) -> u64 {
        self.next_id
    }
}

/// Default specialized on the file-backed form (see [`DratWriter::default`]).
impl Default for LratWriter<BufWriter<File>> {
    fn default() -> Self {
        Self::new()
    }
}

impl<W: Write + Send> Drop for LratWriter<W> {
    fn drop(&mut self) {
        let _ = self.flush();
    }
}

/// Proof trimmer for removing unnecessary clauses
///
/// This analyzes a proof and removes clauses that are not needed for the final derivation
#[derive(Debug)]
pub struct ProofTrimmer {
    /// Clauses that are actually used in the proof
    used_clauses: crate::prelude::HashSet<u64>,
}

impl ProofTrimmer {
    /// Create a new proof trimmer
    pub fn new(final_clause_id: u64) -> Self {
        let mut used = crate::prelude::HashSet::new();
        used.insert(final_clause_id);

        Self { used_clauses: used }
    }

    /// Mark a clause and its dependencies as used
    pub fn mark_used(&mut self, clause_id: u64, dependencies: &[u64]) {
        if self.used_clauses.insert(clause_id) {
            // Also mark dependencies as used
            for &dep_id in dependencies {
                self.used_clauses.insert(dep_id);
            }
        }
    }

    /// Check if a clause is used in the trimmed proof
    pub fn is_used(&self, clause_id: u64) -> bool {
        self.used_clauses.contains(&clause_id)
    }

    /// Trim a proof by removing unused clauses
    ///
    /// This reads a proof file and writes a trimmed version
    pub fn trim_proof(
        &self,
        input_path: impl AsRef<Path>,
        output_path: impl AsRef<Path>,
    ) -> std::io::Result<usize> {
        use std::io::{BufRead, BufReader};

        let input = File::open(input_path)?;
        let reader = BufReader::new(input);

        let output = File::create(output_path)?;
        let mut writer = BufWriter::new(output);

        let mut trimmed_count = 0;

        for line in reader.lines() {
            let line = line?;
            let line = line.trim();

            if line.is_empty() {
                continue;
            }

            // Parse the clause ID from the line
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.is_empty() {
                continue;
            }

            // First part should be the clause ID
            if let Ok(clause_id) = parts[0].parse::<u64>() {
                if self.is_used(clause_id) {
                    // Keep this clause
                    writeln!(writer, "{}", line)?;
                } else {
                    // Trim this clause
                    trimmed_count += 1;
                }
            } else {
                // Not a valid clause line, keep it (might be a comment)
                writeln!(writer, "{}", line)?;
            }
        }

        writer.flush()?;

        Ok(trimmed_count)
    }

    /// Get the number of used clauses
    pub fn num_used_clauses(&self) -> usize {
        self.used_clauses.len()
    }
}

impl Default for ProofTrimmer {
    fn default() -> Self {
        Self::new(0)
    }
}

#[cfg(test)]
mod tests;
