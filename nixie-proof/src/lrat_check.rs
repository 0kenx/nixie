//! Pure-Rust LRAT (Linear RAT) proof checker.
//!
//! An LRAT proof augments a plain DRAT proof with, for every added clause, an
//! explicit **hint chain**: the ids of clauses that – when unit-propagated in
//! the given order after the new clause's literals are assumed false – reach
//! a conflict. Because the hints are given rather than searched for, checking
//! an LRAT proof only ever needs *forward* unit propagation guided by the
//! hint list, never the backward RAT search a plain DRAT checker performs.
//! That is what makes an LRAT checker small enough to trust: this module is
//! the whole thing, no external tool required.
//!
//! # Format
//!
//! Text LRAT, one record per line (matches what `nixie-sat`'s `LratWriter`
//! emits – not linked here, as this crate does not unconditionally depend on
//! `nixie-sat` – and what the reference `lrat-check` tool reads):
//!
//! - Addition: `<id> <lit>… 0 <hint>… 0` – `id` is the clause's own id,
//!   `<lit>…` its literals (DIMACS convention, terminated by a literal `0`),
//!   `<hint>…` the RUP chain (clause ids, also terminated by `0`; may be
//!   empty, in which case only the mandatory terminating `0` appears).
//! - Deletion: `<id> d <clause-id>… 0` – the leading `id` is cosmetic (the id
//!   of the most-recently-added clause, per the LRAT convention); what
//!   matters is the `d` marker and the list of now-inactive clause ids.
//!
//! Original (input-formula) clauses are not part of the LRAT stream itself –
//! they are supplied separately, numbered `1..=N` in the order given, exactly
//! as a checker reading an accompanying DIMACS CNF file would number the
//! lines of that file.
//!
//! # Checking algorithm
//!
//! For each addition line, in order:
//!
//! 1. Assume every literal of the new clause is **false** (the negation of
//!    the clause being added).
//! 2. Replay the hint chain: each hint's clause must, under the assumption
//!    built so far, be either already satisfied (a literal already true –
//!    skipped as a harmless no-op) or have at most one literal not yet
//!    assigned. An unassigned literal is a propagation: it is assigned true
//!    and the walk continues. A hint clause with every literal false is the
//!    conflict the chain was building toward – checking that addition line
//!    succeeds immediately (any hints left unprocessed after that point are
//!    simply unused, which is allowed).
//! 3. If the hint chain runs out without ever reaching a fully-false clause,
//!    or a hint clause has more than one unassigned literal, or a hint
//!    references an id that is not currently active (never added, or since
//!    deleted), the line fails to verify and the whole proof is rejected.
//!
//! A clause whose own literals contain both a variable and its negation
//! (a tautology) trivially verifies: assuming its negation is self-
//! contradictory before any hint is even consulted.
//!
//! Deletion lines remove their listed ids from the active set; a later hint
//! referencing a deleted id fails to verify, matching real LRAT semantics
//! (`lrat-check` rejects the same).
//!
//! The proof as a whole verifies UNSAT once *any* clause with zero literals
//! is active – either an original clause supplied directly as `[]`, or one
//! derived by a verified addition line.

use std::collections::HashMap;
use std::fmt;
use std::fs;
use std::io;
use std::io::BufRead;
use std::io::BufReader;
use std::path::Path;

/// Outcome of checking one LRAT proof against its original clause set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LratCheckReport {
    /// `true` iff the proof verified: every addition line's hint chain
    /// checked out and the stream produced (or was given) an empty clause.
    pub verified: bool,
    /// Number of addition lines whose RUP check succeeded before the report
    /// was finalized (a rejected proof's count stops at the failing line).
    pub additions_checked: usize,
    /// Number of deletion lines processed.
    pub deletions_applied: usize,
    /// `None` when `verified` is `true`; otherwise a human-readable reason a
    /// reviewer or test assertion can match against.
    pub failure: Option<String>,
}

impl LratCheckReport {
    fn reject(
        reason: impl Into<String>,
        additions_checked: usize,
        deletions_applied: usize,
    ) -> Self {
        Self {
            verified: false,
            additions_checked,
            deletions_applied,
            failure: Some(reason.into()),
        }
    }

    fn accept(additions_checked: usize, deletions_applied: usize) -> Self {
        Self {
            verified: true,
            additions_checked,
            deletions_applied,
            failure: None,
        }
    }
}

/// Errors from the file-based entry point ([`check_lrat_files`]) that occur
/// before any proof checking can even begin.
#[derive(Debug)]
pub enum LratCheckIoError {
    /// Reading the CNF or LRAT file failed.
    Io(io::Error),
    /// The CNF text was not well-formed DIMACS: a clause token was neither a
    /// literal nor the `0` terminator. Surfaced as an error rather than
    /// silently dropped – see `parse_dimacs_clauses` (a private function, not
    /// part of this crate's public API) for why silently skipping a bad
    /// token is unsafe for a checker (it would under-count the clause's
    /// literals, potentially turning a real original clause into one the
    /// checker treats as easier to satisfy than it actually is).
    MalformedCnf(String),
}

impl fmt::Display for LratCheckIoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "I/O error reading proof input: {e}"),
            Self::MalformedCnf(reason) => write!(f, "malformed CNF input: {reason}"),
        }
    }
}

impl std::error::Error for LratCheckIoError {}

impl From<io::Error> for LratCheckIoError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

/// Truth value of a literal under a partial assignment, keyed by variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LitStatus {
    True,
    False,
    Unassigned,
}

/// A partial assignment over DIMACS variables (positive `i32`s), recording
/// each assigned variable's truth value.
struct Assignment(HashMap<i32, bool>);

impl Assignment {
    fn new() -> Self {
        Self(HashMap::new())
    }

    fn status(&self, lit: i32) -> LitStatus {
        match self.0.get(&lit.abs()) {
            None => LitStatus::Unassigned,
            Some(&var_is_true) => {
                if (lit > 0) == var_is_true {
                    LitStatus::True
                } else {
                    LitStatus::False
                }
            }
        }
    }

    /// Assign `lit` true. Returns `false` if `lit`'s variable was already
    /// assigned to the *opposite* value (a genuine contradiction, distinct
    /// from re-affirming an already-consistent value).
    fn assign_true(&mut self, lit: i32) -> bool {
        let var = lit.abs();
        let want = lit > 0;
        match self.0.get(&var) {
            Some(&have) => have == want,
            None => {
                self.0.insert(var, want);
                true
            }
        }
    }
}

/// Verify one addition line's hint chain: does assuming `clause`'s negation
/// and replaying `hints` in order (against `active`) reach a clause every one
/// of whose literals is false?
fn rup_check(active: &HashMap<i64, Vec<i32>>, clause: &[i32], hints: &[i64]) -> Result<(), String> {
    let mut assigned = Assignment::new();

    // Assume the new clause's negation: every one of its own literals is
    // false. A clause that contains both `x` and `-x` makes this assumption
    // self-contradictory immediately – trivially RUP, no hints needed.
    for &lit in clause {
        if !assigned.assign_true(-lit) {
            return Ok(());
        }
    }

    for &hint_id in hints {
        let Some(hint_clause) = active.get(&hint_id) else {
            return Err(format!(
                "hint {hint_id} does not reference a currently active clause \
                 (never added, or deleted before this point)"
            ));
        };

        let mut satisfied = false;
        let mut unassigned_lit: Option<i32> = None;
        let mut has_multiple_unassigned = false;

        for &lit in hint_clause {
            match assigned.status(lit) {
                LitStatus::True => {
                    satisfied = true;
                    break;
                }
                LitStatus::False => {}
                LitStatus::Unassigned => {
                    // Duplicate literals count once: a clause is a SET of
                    // literals, so `(-270, -39, -39)` under `270` is unit on
                    // `-39` (both copies become true by one propagation).
                    // Counting entries instead would reject correct proofs
                    // whose clauses carry duplicates (found on the certified
                    // gate's Tseitin output for or-terms with repeated
                    // argument terms, 2026-09).
                    if unassigned_lit.is_some_and(|u| u != lit) {
                        has_multiple_unassigned = true;
                    } else {
                        unassigned_lit = Some(lit);
                    }
                }
            }
        }

        if satisfied {
            // Already true under the current assignment: a harmless no-op
            // hint (this admits redundant hints a solver-side hint builder
            // may include without needing to prove minimality).
            continue;
        }

        match unassigned_lit {
            None => {
                // Every literal false: this hint clause is the conflict.
                // Any hints after this one are simply unused.
                return Ok(());
            }
            Some(lit) if !has_multiple_unassigned => {
                // Exactly one literal left undetermined: it must be true for
                // the clause to hold, so propagate it.
                let ok = assigned.assign_true(lit);
                debug_assert!(
                    ok,
                    "a literal reported Unassigned by `status` cannot already \
                     disagree with its own forced value"
                );
            }
            _ => {
                return Err(format!(
                    "hint {hint_id} is not unit under the assignment built so far \
                     (more than one literal still undetermined)"
                ));
            }
        }
    }

    Err("hint chain exhausted without deriving a conflict".to_string())
}

/// One parsed LRAT record.
enum LratLine {
    Addition {
        id: i64,
        lits: Vec<i32>,
        hints: Vec<i64>,
    },
    Deletion {
        ids: Vec<i64>,
    },
}

/// Parse one non-empty, non-comment LRAT text line.
fn parse_lrat_line(line: &str, line_no: usize) -> Result<LratLine, String> {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    let mut idx = 0;

    let _id: i64 = tokens
        .first()
        .ok_or_else(|| format!("line {line_no}: empty record"))?
        .parse()
        .map_err(|_| format!("line {line_no}: leading id is not an integer"))?;
    idx += 1;

    if tokens.get(idx) == Some(&"d") {
        idx += 1;
        let mut ids = Vec::new();
        loop {
            let tok = tokens
                .get(idx)
                .ok_or_else(|| format!("line {line_no}: deletion line missing terminating 0"))?;
            idx += 1;
            let v: i64 = tok.parse().map_err(|_| {
                format!("line {line_no}: non-integer token {tok:?} in deletion ids")
            })?;
            if v == 0 {
                break;
            }
            ids.push(v);
        }
        return Ok(LratLine::Deletion { ids });
    }

    let mut lits = Vec::new();
    loop {
        let tok = tokens
            .get(idx)
            .ok_or_else(|| format!("line {line_no}: addition line missing literal terminator 0"))?;
        idx += 1;
        let v: i32 = tok
            .parse()
            .map_err(|_| format!("line {line_no}: non-integer token {tok:?} in literals"))?;
        if v == 0 {
            break;
        }
        lits.push(v);
    }

    let mut hints = Vec::new();
    loop {
        let tok = tokens
            .get(idx)
            .ok_or_else(|| format!("line {line_no}: addition line missing hint terminator 0"))?;
        idx += 1;
        let v: i64 = tok
            .parse()
            .map_err(|_| format!("line {line_no}: non-integer token {tok:?} in hints"))?;
        if v == 0 {
            break;
        }
        hints.push(v);
    }

    Ok(LratLine::Addition {
        id: {
            // Re-derive from the first token rather than reusing `_id` so a
            // malformed leading id (non-fatal above, since the leading id on
            // an addition line is itself the value we want) still surfaces
            // as the actual assigned id for the new clause.
            tokens[0]
                .parse()
                .map_err(|_| format!("line {line_no}: leading id is not an integer"))?
        },
        lits,
        hints,
    })
}

/// What one record did to a check in progress.
enum RecordOutcome {
    /// The proof is still open: read the next record.
    Continue,
    /// The empty clause is active: the proof is verified.
    Accept,
    /// A record failed to verify (the reason is in the checker's report).
    Reject,
}

/// The state of one check in progress: the active clause table and the two
/// counters, moved along one record at a time by [`LratChecker::check_record`].
/// Both entry points – the string ([`check_lrat_proof`]) and the file
/// ([`check_lrat_files`]) – run this same machine, so they accept, reject
/// and count identically.
struct LratChecker {
    active: HashMap<i64, Vec<i32>>,
    additions_checked: usize,
    deletions_applied: usize,
    /// The report of a check that is over: an original clause is empty (the
    /// proof is complete before the first record), or a record accepted or
    /// rejected.  A record after it is not parsed.
    done: Option<LratCheckReport>,
}

impl LratChecker {
    /// Number the original clauses `1..=n` in the order given and install
    /// them as the active set.
    fn new(original_clauses: &[Vec<i32>]) -> Self {
        let mut active: HashMap<i64, Vec<i32>> = HashMap::new();
        let mut done = None;
        for (i, clause) in original_clauses.iter().enumerate() {
            if clause.is_empty() {
                // An empty clause given directly in the input formula is, on
                // its own, a complete proof of UNSAT – no LRAT lines need to
                // run.
                done = Some(LratCheckReport::accept(0, 0));
                break;
            }
            active.insert((i + 1) as i64, clause.clone());
        }
        Self {
            active,
            additions_checked: 0,
            deletions_applied: 0,
            done,
        }
    }

    /// Check one physical line of the proof (`line_no` is its 1-based number
    /// in the stream).  A blank or comment line is skipped; a check that is
    /// already over does not parse it.
    fn check_record(&mut self, raw_line: &str, line_no: usize) -> RecordOutcome {
        if self.done.is_some() {
            return RecordOutcome::Continue;
        }
        let line = raw_line.trim();
        if line.is_empty() {
            return RecordOutcome::Continue;
        }
        let parsed = match parse_lrat_line(line, line_no) {
            Ok(p) => p,
            Err(reason) => {
                self.done = Some(LratCheckReport::reject(
                    reason,
                    self.additions_checked,
                    self.deletions_applied,
                ));
                return RecordOutcome::Reject;
            }
        };
        match parsed {
            LratLine::Deletion { ids } => {
                for id in ids {
                    self.active.remove(&id);
                }
                self.deletions_applied += 1;
                RecordOutcome::Continue
            }
            LratLine::Addition { id, lits, hints } => {
                if let Err(reason) = rup_check(&self.active, &lits, &hints) {
                    let message = format!(
                        "line {line_no}: addition of clause {id} failed to verify: {reason}"
                    );
                    self.done = Some(LratCheckReport::reject(
                        message,
                        self.additions_checked,
                        self.deletions_applied,
                    ));
                    return RecordOutcome::Reject;
                }
                let is_empty = lits.is_empty();
                self.active.insert(id, lits);
                self.additions_checked += 1;
                if is_empty {
                    self.done = Some(LratCheckReport::accept(
                        self.additions_checked,
                        self.deletions_applied,
                    ));
                    return RecordOutcome::Accept;
                }
                RecordOutcome::Continue
            }
        }
    }

    /// The report of a stream that ended with the check still open.
    fn finish(&mut self) -> LratCheckReport {
        self.done
            .get_or_insert_with(|| {
                LratCheckReport::reject(
                    "proof stream ended without ever deriving (or being given) the empty clause",
                    self.additions_checked,
                    self.deletions_applied,
                )
            })
            .clone()
    }
}

/// Check an LRAT text proof against its original clause set.
///
/// `original_clauses` are numbered `1..=original_clauses.len()` in the order
/// given (matching a DIMACS CNF file's clause-line order); `lrat_text` is the
/// proof body, one record per line, as described in the module documentation.
///
/// Never panics: every malformed-input path (bad token, out-of-range hint,
/// unterminated record, exhausted hint chain) is reported through
/// [`LratCheckReport::failure`] rather than a panic or an `unwrap`.
#[must_use]
pub fn check_lrat_proof(original_clauses: &[Vec<i32>], lrat_text: &str) -> LratCheckReport {
    let mut checker = LratChecker::new(original_clauses);
    for (i, raw_line) in lrat_text.lines().enumerate() {
        if !matches!(
            checker.check_record(raw_line, i + 1),
            RecordOutcome::Continue
        ) {
            break;
        }
    }
    checker.finish()
}

/// Parse a minimal DIMACS CNF file: skip `c` comment lines and the `p cnf …`
/// header, read every remaining clause (whitespace-separated integers,
/// terminated by a literal `0`) into a `Vec<i32>`.
///
/// Two failure-shaped inputs get careful handling, both because a checker
/// that reads originals from this output is only as trustworthy as this
/// parse:
///
/// - Some SATLIB-era generators end the clause section with a bare `%` line
///   before trailing junk (a repeated literal count, a filename, …). Reading
///   past it – as `nixie-sat`'s own `dimacs.rs` reader does not – would parse
///   that junk as more clause tokens; a lone digit trailer like `0\n` reads
///   as a spurious **empty** original clause, and an empty original clause
///   makes *any* LRAT stream vacuously verify (the empty clause is already
///   present, no derivation needed) regardless of what the real formula
///   says. Stopping at `%`, mirroring `nixie-sat/src/dimacs.rs`, closes that
///   hole.
/// - A token that is neither a valid `i32` literal nor absent used to be
///   silently skipped. Dropping a stray token out of a clause *shortens*
///   that clause, which only ever makes it easier to satisfy – silently
///   strengthening the formula the checker verifies against relative to what
///   the input file actually says. Every token must parse; one that does not
///   is now a hard error.
fn parse_dimacs_clauses(text: &str) -> Result<Vec<Vec<i32>>, String> {
    let mut clauses = Vec::new();
    let mut current: Vec<i32> = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') || line.starts_with('p') {
            continue;
        }
        if line.starts_with('%') {
            break;
        }
        for tok in line.split_whitespace() {
            let v: i32 = tok
                .parse()
                .map_err(|_| format!("token {tok:?} is not a valid DIMACS literal"))?;
            if v == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                current.push(v);
            }
        }
    }
    // A trailing clause with no terminating 0 on the final line is still
    // meaningful content; DIMACS requires the terminator, but there is no
    // reason to silently drop a well-intentioned final clause a strict
    // writer always terminates anyway.
    if !current.is_empty() {
        clauses.push(current);
    }
    Ok(clauses)
}

/// [`check_lrat_proof`], reading the original formula and the LRAT proof
/// from files (a minimal DIMACS CNF reader and a plain LRAT text reader –
/// this crate never shells out to an external tool).
///
/// The proof is STREAMED: one record at a time through a `BufReader` into
/// the shared checking machine, so the proof is never held as one string.
/// On a deletion-heavy proof the live clause table stays small while the
/// proof bytes grow without bound, and the resident memory is that table
/// plus the longest record rather than the file.  The contract of the former
/// read-to-string reader is kept whole: a byte that is not valid UTF-8, or
/// an I/O error, anywhere in the file is an error whether it comes before
/// or after the record that decides the proof – the records after that one
/// are drained unread, which costs the read and no memory.
pub fn check_lrat_files(
    cnf_path: impl AsRef<Path>,
    lrat_path: impl AsRef<Path>,
) -> Result<LratCheckReport, LratCheckIoError> {
    let cnf_text = fs::read_to_string(cnf_path)?;
    let clauses = parse_dimacs_clauses(&cnf_text).map_err(LratCheckIoError::MalformedCnf)?;
    let mut checker = LratChecker::new(&clauses);
    let mut reader = BufReader::new(fs::File::open(lrat_path)?);
    // One reusable line buffer: a record's text lives only as long as its
    // check, and the drain after the deciding record allocates nothing per
    // line.  `read_line` validates UTF-8 as it reads, which is what keeps
    // the whole-file contract below.
    let mut buffer = String::new();
    let mut line_no = 0usize;
    let report = loop {
        buffer.clear();
        // `0` is end of file; the trailing newline, when present, is not
        // part of the record (and a `\r` before it goes with the trim).
        let n = reader.read_line(&mut buffer)?;
        if n == 0 {
            break checker.finish();
        }
        line_no += 1;
        let line = buffer.strip_suffix('\n').unwrap_or(&buffer);
        if !matches!(checker.check_record(line, line_no), RecordOutcome::Continue) {
            break checker.finish();
        }
    };
    while reader.read_line(&mut buffer)? > 0 {}
    Ok(report)
}

#[cfg(test)]
mod tests;
