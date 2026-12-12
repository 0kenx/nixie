//! DIMACS CNF format parser and writer
//!
//! DIMACS CNF is the standard format for SAT problems.
//! Format:
//! - Comments start with 'c'
//! - Problem line: p cnf <num_vars> <num_clauses>
//! - Clause lines: space-separated literals ending with 0
//! - Positive literal i represents variable i, negative -i represents NOT i

mod qdimacs;

pub use qdimacs::{QDimacsCnf, Quantifier, QuantifierBlock};

use crate::literal::{Lit, Var};
use crate::prelude::*;
use crate::solver::{Solver, SolverResult};
use core::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;

/// Error type for DIMACS parsing
#[derive(Debug)]
pub enum DimacsError {
    /// I/O error
    Io(io::Error),
    /// Parse error
    Parse(String),
    /// Invalid problem line
    InvalidProblem,
    /// Literal out of range
    LiteralOutOfRange(i32),
}

impl fmt::Display for DimacsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "I/O error: {e}"),
            Self::Parse(msg) => write!(f, "Parse error: {msg}"),
            Self::InvalidProblem => write!(f, "Invalid problem line"),
            Self::LiteralOutOfRange(lit) => write!(f, "Literal out of range: {lit}"),
        }
    }
}

impl core::error::Error for DimacsError {}

impl From<io::Error> for DimacsError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// Default upper bound on the variable count accepted from a `p cnf` header.
///
/// The header value is attacker-controlled and is used to eagerly allocate
/// per-variable state (`Solver::ensure_vars`), so an unbounded value turns a
/// tiny file such as `p cnf 999999999999 1` into an effectively infinite loop
/// and OOM. The bound also ensures every variable has both signed DIMACS
/// representations. Callers can lower it with [`DimacsParser::set_max_vars`].
pub(crate) const DEFAULT_MAX_VARS: usize = Var::MAX_INDEX as usize + 1;

/// DIMACS CNF parser
pub struct DimacsParser {
    num_vars: usize,
    num_clauses: usize,
    max_vars: usize,
    saw_header: bool,
}

impl DimacsParser {
    /// Create a new DIMACS parser
    #[must_use]
    pub fn new() -> Self {
        Self {
            num_vars: 0,
            num_clauses: 0,
            max_vars: DEFAULT_MAX_VARS,
            saw_header: false,
        }
    }

    /// Set the maximum accepted variable count from the `p cnf` header.
    ///
    /// A header declaring more than this many variables is rejected with
    /// [`DimacsError::InvalidProblem`] instead of triggering an unbounded
    /// allocation. Values above `Var::MAX_INDEX + 1` are clamped to that
    /// representation limit.
    pub fn set_max_vars(&mut self, max_vars: usize) {
        self.max_vars = max_vars.min(DEFAULT_MAX_VARS);
    }

    /// Parse a DIMACS file and load into solver
    ///
    /// # Errors
    ///
    /// Returns an error if the file cannot be read or parsed
    pub fn parse_file<P: AsRef<Path>>(
        &mut self,
        path: P,
        solver: &mut Solver,
    ) -> Result<(), DimacsError> {
        let file = File::open(path)?;
        let reader = BufReader::new(file);
        self.parse_reader(reader, solver)
    }

    /// Parse from a reader
    ///
    /// Wraps the byte-level parse implementation (the private
    /// `parse_reader_impl` below) in the bulk-load deferral pair
    /// (`Solver::begin_deferred_big` / `finish_deferred_big`): binary
    /// clauses attach without their BIG edges while parsing, and the graph
    /// is materialized in one exact-size CSR build at the end – same
    /// edges, same per-literal order, no per-literal doubling churn (the
    /// parse-time BIG overshoot measured ~85 MB above live on
    /// worker-class instances, and its freed slack stayed resident in
    /// allocator bins for the whole run). The wrapper shape guarantees the
    /// finish runs on the success AND every error path.
    ///
    /// # Errors
    ///
    /// Returns an error if parsing fails
    pub fn parse_reader<R: BufRead>(
        &mut self,
        reader: R,
        solver: &mut Solver,
    ) -> Result<(), DimacsError> {
        solver.begin_deferred_big();
        let result = self.parse_reader_impl(
            reader,
            &mut SolverSink {
                solver,
                num_vars: 0,
            },
        );
        solver.finish_deferred_big();
        result
    }

    /// Parse a DIMACS CNF from a reader into its clauses, without a solver.
    ///
    /// Same scanner and token semantics as [`Self::parse_reader`]; the
    /// result is the plain [`DimacsCnf`].  The CLI's DIMACS paths read
    /// through this, so the workspace has one DIMACS reader.
    ///
    /// # Errors
    ///
    /// Returns an error if parsing fails
    pub(crate) fn parse_cnf_reader<R: BufRead>(
        &mut self,
        reader: R,
    ) -> Result<DimacsCnf, DimacsError> {
        let mut cnf = DimacsCnf::default();
        self.parse_reader_impl(reader, &mut cnf)?;
        // The plain representation is strict where the solver feed is
        // lenient: a file with no header, or whose clause count differs
        // from the header's, is refused (the CLI's DIMACS command said so
        // before the reader moved here).
        if !self.saw_header {
            return Err(DimacsError::Parse(
                "Missing problem line: expected 'p cnf <vars> <clauses>'".to_string(),
            ));
        }
        if self.num_clauses > 0 && cnf.clauses.len() != self.num_clauses {
            return Err(DimacsError::Parse(format!(
                "Wrong number of clauses: header says {}, file has {}",
                self.num_clauses,
                cnf.clauses.len()
            )));
        }
        Ok(cnf)
    }

    fn parse_reader_impl<R: BufRead, S: DimacsSink>(
        &mut self,
        mut reader: R,
        sink: &mut S,
    ) -> Result<(), DimacsError> {
        // Byte-level scanning: the whole input is read once and tokens are
        // parsed by hand (`[+-]?digits`) instead of `str::parse::<i32>` per
        // whitespace-split token. Semantics are identical to the previous
        // line/token version, including its quirks (a line whose first
        // non-space character is `c` is skipped *entirely*, `%` ends parsing,
        // a token that is not a valid `i32` is an error naming that token).
        let mut current_clause = Vec::new();
        let mut _clauses_read = 0;

        // Chunked window (1 MiB reads + partial-line carry). Reading the
        // whole file into one buffer first (the previous shape) is faster
        // by a hair, but freeing that whole-file mmap raises glibc's
        // dynamic mmap threshold to the file size – every later
        // sub-file-size transient (walk rounds, occurrence lists, lucky
        // snapshots) then allocates from the main heap and stays resident
        // after free, which measured as a ~170 MB permanent RSS floor on
        // clause-dense instances. Scanning line-complete chunks keeps the
        // threshold at its 128 KiB default so those transients stay
        // mmap-backed and return on drop. Tokens never span lines, so
        // carrying the partial tail line to the next window preserves the
        // token stream exactly.
        const CHUNK: usize = 1 << 20;
        let mut window: Vec<u8> = Vec::with_capacity(2 * CHUNK);
        let mut chunk = vec![0u8; CHUNK];
        let mut eof = false;

        // Token scan state: `tok_start..i` is the pending token when
        // `in_token` is set. Tokens never span lines, so the line-oriented
        // classification below sees the same token stream as the previous
        // `split_whitespace` version.
        let mut in_token = false;
        let mut tok_start = 0usize;
        let mut line_has_content = false; // seen a non-whitespace byte this line

        let mut i = 0usize;
        // Prime the first window (short reads are fine – only line-complete
        // prefixes are scanned).
        {
            let n = reader.read(&mut chunk)?;
            if n == 0 {
                eof = true;
            } else {
                window.extend_from_slice(&chunk[..n]);
            }
        }
        let mut text: &str = core::str::from_utf8(&window)
            .map_err(|e| DimacsError::Io(io::Error::new(io::ErrorKind::InvalidData, e)))?;
        let mut bytes: &[u8] = text.as_bytes();
        let mut limit: usize = if eof {
            bytes.len()
        } else {
            bytes.iter().rposition(|&b| b == b'\n').map_or(0, |p| p + 1)
        };
        'chunks: while i <= limit {
            // End of the line-complete prefix (or an initially line-less
            // window): carry the partial tail forward and refill. At EOF
            // the whole window is scannable, with a synthetic final
            // newline for a trailing partial line – exactly the
            // whole-buffer version's end-of-input behaviour.
            if i == limit && !eof {
                window.copy_within(limit.., 0);
                window.truncate(window.len() - limit);
                let n = reader.read(&mut chunk)?;
                if n == 0 {
                    eof = true;
                } else {
                    window.extend_from_slice(&chunk[..n]);
                }
                text = core::str::from_utf8(&window)
                    .map_err(|e| DimacsError::Io(io::Error::new(io::ErrorKind::InvalidData, e)))?;
                bytes = text.as_bytes();
                limit = if eof {
                    bytes.len()
                } else {
                    match bytes.iter().rposition(|&b| b == b'\n') {
                        Some(p) => p + 1,
                        // No complete line in the window yet (>1 MiB line):
                        // keep reading.
                        None => 0,
                    }
                };
                i = 0;
                continue 'chunks;
            }
            let at_end = eof && i == limit;
            let b = if at_end { b'\n' } else { bytes[i] };

            if at_end || b == b'\n' {
                // End of line: flush any pending token first.
                if in_token {
                    let token = &text[tok_start..i];
                    flush_token(token, &mut current_clause, sink, &mut _clauses_read)?;
                    in_token = false;
                }
                if at_end {
                    break 'chunks;
                }
                // Line-level classification happens on the FIRST content byte
                // of a line; a directive byte consumed it already.
                if !line_has_content {
                    i += 1;
                    continue;
                }
                line_has_content = false;
                i += 1;
                continue;
            }

            let is_space = matches!(b, b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c');
            if is_space {
                if in_token {
                    let token = &text[tok_start..i];
                    flush_token(token, &mut current_clause, sink, &mut _clauses_read)?;
                    in_token = false;
                }
                i += 1;
                continue;
            }

            if !line_has_content && !in_token {
                // First non-space byte of a line: check the line directives
                // exactly like the line-based parser did.
                line_has_content = true;
                match b {
                    b'c' => {
                        // Skip the remainder of this line entirely.
                        while i < limit && bytes[i] != b'\n' {
                            i += 1;
                        }
                        line_has_content = false;
                        continue;
                    }
                    b'%' => break 'chunks,
                    b'p' => {
                        // Collect the rest of the line and hand it to the
                        // problem-line parser.
                        let start = i;
                        while i < limit && bytes[i] != b'\n' {
                            i += 1;
                        }
                        let line = &text[start..i];
                        self.parse_problem_line(line.trim_end())?;
                        sink.problem(self.num_vars, self.num_clauses)?;
                        line_has_content = false;
                        continue;
                    }
                    _ => {}
                }
            }

            if !in_token {
                in_token = true;
                tok_start = i;
            }
            i += 1;
        }

        // Handle case where last clause doesn't end with 0: the solver feed
        // takes it, the plain representation refuses it.
        if !current_clause.is_empty() {
            sink.unterminated_clause(&current_clause)?;
            _clauses_read += 1;
        }

        // Verify we read the expected number of clauses
        #[cfg(feature = "analyze-debug")]
        if self.num_clauses > 0 && _clauses_read != self.num_clauses {
            tracing::debug!(
                "Warning: Expected {} clauses but read {}",
                self.num_clauses,
                _clauses_read
            );
        }

        Ok(())
    }

    /// Parse the problem line: p cnf <num_vars> <num_clauses>
    fn parse_problem_line(&mut self, line: &str) -> Result<(), DimacsError> {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 4 || parts[0] != "p" || parts[1] != "cnf" {
            return Err(DimacsError::InvalidProblem);
        }

        self.num_vars = parts[2]
            .parse()
            .map_err(|_| DimacsError::Parse("Invalid number of variables".to_string()))?;
        self.num_clauses = parts[3]
            .parse()
            .map_err(|_| DimacsError::Parse("Invalid number of clauses".to_string()))?;
        self.saw_header = true;

        // Reject an adversarial variable count before it is handed to
        // `Solver::ensure_vars`, which would otherwise allocate per-variable
        // state in a loop (hang / OOM). Every index must also support both
        // signs in DIMACS, so `max_vars` never exceeds DEFAULT_MAX_VARS.
        if self.num_vars > self.max_vars {
            return Err(DimacsError::InvalidProblem);
        }

        Ok(())
    }

    /// Get number of variables
    #[must_use]
    pub const fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// Get number of clauses
    #[must_use]
    pub const fn num_clauses(&self) -> usize {
        self.num_clauses
    }
}

impl Default for DimacsParser {
    fn default() -> Self {
        Self::new()
    }
}

/// What the scanner does with a header, a literal and a finished clause.
///
/// The scanner ([`DimacsParser`]) owns the token semantics; the sink owns
/// the representation: [`SolverSink`] feeds a [`Solver`], [`DimacsCnf`]
/// collects the clauses.
trait DimacsSink {
    /// A `p cnf <vars> <clauses>` header; every later [`Self::literal`] is
    /// checked against `num_vars`.
    ///
    /// # Errors
    ///
    /// Returns an error if the sink cannot take a problem of that size.
    fn problem(&mut self, num_vars: usize, num_clauses: usize) -> Result<(), DimacsError>;
    /// A non-zero literal of the clause being scanned.
    ///
    /// # Errors
    ///
    /// Returns an error if the literal is out of range.
    fn literal(&mut self, dimacs_lit: i32) -> Result<(), DimacsError>;
    /// A clause ended by `0`, in DIMACS literals.
    fn end_clause(&mut self, clause: &[i32]);
    /// A trailing clause the input ended before its `0`; the default takes
    /// it like any other, the strict representation refuses it.
    ///
    /// # Errors
    ///
    /// Returns an error if the sink refuses an unterminated clause.
    fn unterminated_clause(&mut self, clause: &[i32]) -> Result<(), DimacsError> {
        self.end_clause(clause);
        Ok(())
    }
}

/// `[+-]?digits` as an `i32`, or `None` for any other token.
#[inline]
fn parse_i32(token: &str) -> Option<i32> {
    let neg = token.starts_with('-');
    let digits = token.strip_prefix(['+', '-']).unwrap_or(token);
    if digits.is_empty() {
        return None;
    }
    let mut acc: i64 = 0;
    for b in digits.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc * 10 + i64::from(b - b'0');
        if acc > i32::MAX as i64 + 1 {
            return None;
        }
    }
    let v = if neg { -acc } else { acc };
    if v < i32::MIN as i64 || v > i32::MAX as i64 {
        return None;
    }
    Some(v as i32)
}

/// One token of the clause body: `0` ends the clause, anything else is a
/// literal (or an error naming the token).
fn flush_token<S: DimacsSink>(
    token: &str,
    current_clause: &mut Vec<i32>,
    sink: &mut S,
    clauses_read: &mut usize,
) -> Result<(), DimacsError> {
    match parse_i32(token) {
        Some(0) => {
            sink.end_clause(current_clause);
            current_clause.clear();
            *clauses_read += 1;
        }
        Some(v) => {
            sink.literal(v)?;
            current_clause.push(v);
        }
        None => return Err(DimacsError::Parse(format!("Invalid literal: {token}"))),
    }
    Ok(())
}

/// The solver-facing sink: clauses are added to the solver as they end,
/// literals are mapped to internal `Lit`s (validated at literal time, so
/// the mapping at clause end cannot fail).
struct SolverSink<'a> {
    solver: &'a mut Solver,
    num_vars: usize,
}

impl DimacsSink for SolverSink<'_> {
    fn problem(&mut self, num_vars: usize, num_clauses: usize) -> Result<(), DimacsError> {
        self.num_vars = num_vars;
        self.solver.ensure_vars(num_vars);
        // Exact-size the id→ref table from the header count (bounded; see
        // `reserve_clause_slots`).
        if num_clauses > 0 {
            self.solver.reserve_clause_slots(num_clauses);
        }
        Ok(())
    }

    fn literal(&mut self, dimacs_lit: i32) -> Result<(), DimacsError> {
        check_literal(dimacs_lit, self.num_vars)
    }

    fn end_clause(&mut self, clause: &[i32]) {
        let lits: Vec<Lit> = clause.iter().map(|&v| dimacs_to_lit(v)).collect();
        self.solver.add_clause(lits);
    }
}

/// A plain DIMACS CNF problem: the header counts and the clauses in file
/// order, in DIMACS literals (1-indexed, negative for negation).  An empty
/// clause is the empty clause.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DimacsCnf {
    /// Number of variables from the `p cnf` header.
    pub num_vars: usize,
    /// Number of clauses from the `p cnf` header (0 when absent).
    pub num_clauses: usize,
    /// Clauses in file order.
    pub clauses: Vec<Vec<i32>>,
}

impl DimacsCnf {
    /// Parse a DIMACS CNF from a reader through the workspace's one DIMACS
    /// scanner ([`DimacsParser`]).
    ///
    /// # Errors
    ///
    /// Returns an error if parsing fails.
    pub fn parse<R: BufRead>(reader: R) -> Result<Self, DimacsError> {
        DimacsParser::new().parse_cnf_reader(reader)
    }

    /// Write the problem in DIMACS CNF.
    ///
    /// # Errors
    ///
    /// Returns an error if the writer fails.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writeln!(writer, "p cnf {} {}", self.num_vars, self.clauses.len())?;
        for clause in &self.clauses {
            for &lit in clause {
                write!(writer, "{lit} ")?;
            }
            writeln!(writer, "0")?;
        }
        Ok(())
    }
}

impl DimacsSink for DimacsCnf {
    fn problem(&mut self, num_vars: usize, num_clauses: usize) -> Result<(), DimacsError> {
        self.num_vars = num_vars;
        self.num_clauses = num_clauses;
        Ok(())
    }

    fn literal(&mut self, dimacs_lit: i32) -> Result<(), DimacsError> {
        check_literal(dimacs_lit, self.num_vars)
    }

    fn end_clause(&mut self, clause: &[i32]) {
        self.clauses.push(clause.to_vec());
    }

    fn unterminated_clause(&mut self, _clause: &[i32]) -> Result<(), DimacsError> {
        Err(DimacsError::Parse(
            "Unterminated clause: the last clause has no closing 0".to_string(),
        ))
    }
}

/// Reject a literal the header cannot name (`0`, `i32::MIN`, or an index
/// above `num_vars`).
fn check_literal(dimacs_lit: i32, num_vars: usize) -> Result<(), DimacsError> {
    if dimacs_lit == 0 {
        return Err(DimacsError::Parse("Literal cannot be 0".to_string()));
    }
    let abs_val = dimacs_lit.unsigned_abs();
    if dimacs_lit == i32::MIN || abs_val as usize > num_vars {
        return Err(DimacsError::LiteralOutOfRange(dimacs_lit));
    }
    Ok(())
}

/// DIMACS literal (1-indexed, negative for negation) to internal `Lit`;
/// the literal has passed [`check_literal`].
fn dimacs_to_lit(dimacs_lit: i32) -> Lit {
    // DIMACS uses 1-indexed variables, we use 0-indexed
    let var = Var::new(dimacs_lit.unsigned_abs() - 1);
    if dimacs_lit > 0 {
        Lit::pos(var)
    } else {
        Lit::neg(var)
    }
}

/// DIMACS CNF writer
pub struct DimacsWriter;

impl DimacsWriter {
    /// Write a SAT problem to a file in DIMACS format
    ///
    /// # Errors
    ///
    /// Returns an error if the file cannot be written
    pub fn write_cnf<P: AsRef<Path>>(
        path: P,
        num_vars: usize,
        clauses: &[Vec<Lit>],
    ) -> Result<(), DimacsError> {
        let mut file = File::create(path)?;
        Self::write_cnf_to(&mut file, num_vars, clauses)
    }

    /// Write CNF to a writer
    ///
    /// # Errors
    ///
    /// Returns an error if writing fails
    pub fn write_cnf_to<W: Write>(
        writer: &mut W,
        num_vars: usize,
        clauses: &[Vec<Lit>],
    ) -> Result<(), DimacsError> {
        // Validate before writing any output; raw encodings can bypass the
        // checked literal constructors.
        if num_vars > DEFAULT_MAX_VARS {
            return Err(DimacsError::InvalidProblem);
        }
        for lit in clauses.iter().flatten() {
            if lit.try_to_dimacs().is_none() || lit.var().index() >= num_vars {
                return Err(DimacsError::Parse(
                    "unrepresentable or undeclared literal".into(),
                ));
            }
        }
        // Write header
        writeln!(writer, "c DIMACS CNF")?;
        writeln!(writer, "p cnf {} {}", num_vars, clauses.len())?;

        // Write clauses
        for clause in clauses {
            for &lit in clause {
                write!(writer, "{} ", lit.to_dimacs())?;
            }
            writeln!(writer, "0")?;
        }

        Ok(())
    }

    /// Write a model (satisfying assignment) to a file
    ///
    /// # Errors
    ///
    /// Returns an error if the file cannot be written
    pub fn write_model<P: AsRef<Path>>(
        path: P,
        solver: &Solver,
        result: SolverResult,
    ) -> Result<(), DimacsError> {
        let mut file = File::create(path)?;
        Self::write_model_to(&mut file, solver, result)
    }

    /// Write model to a writer
    ///
    /// # Errors
    ///
    /// Returns an error if writing fails
    pub fn write_model_to<W: Write>(
        writer: &mut W,
        solver: &Solver,
        result: SolverResult,
    ) -> Result<(), DimacsError> {
        use crate::literal::LBool;

        match result {
            SolverResult::Sat => {
                writeln!(writer, "s SATISFIABLE")?;
                write!(writer, "v ")?;
                for i in 0..solver.num_vars() {
                    let var = Var::new(i as u32);
                    let value = solver.model_value(var);
                    let dimacs_lit = if value == LBool::True {
                        (i + 1) as i32
                    } else {
                        -((i + 1) as i32)
                    };
                    write!(writer, "{dimacs_lit} ")?;
                }
                writeln!(writer, "0")?;
            }
            SolverResult::Unsat => {
                writeln!(writer, "s UNSATISFIABLE")?;
            }
            SolverResult::Unknown => {
                writeln!(writer, "s UNKNOWN")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
