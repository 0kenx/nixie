//! String Replace Operations
//!
//! Advanced string replacement constraint generation and solving:
//! - **replace**: Replace first occurrence
//! - **replaceAll**: Replace all occurrences
//! - **replaceRe**: Replace with regex pattern
//! - **replaceReAll**: Replace all regex matches
//!
//! ## SMT-LIB2 Support
//!
//! ```smt2
//! (assert (= (str.replace s "hello" "world") result))
//! (assert (= (str.replace_all s "a" "b") result))
//! (assert (= (str.replace_re s (re.++ (str.to_re "a") (re.* re.allchar)) "X") result))
//! ```
//!
//! ## Indexing convention
//!
//! SMT-LIB strings are sequences of Unicode scalar values, and the rest of the
//! string theory (`ground_solver::eval`, `solver`, `word_eq`, …) counts one
//! scalar as one character. This module follows the same convention: every
//! position and length exposed or consumed here – `find_all_positions`,
//! `count_occurrences`, `compute_result_length`, `estimate_result_bounds`, and
//! the regex scan internals – is measured in `char`s, never in UTF-8 bytes.
//! For pure-ASCII input the two coincide, so ASCII behaviour is unchanged.

use super::regex::Regex;
use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_core::error::{NixieError, Result};

/// Replace operation mode
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReplaceMode {
    /// Replace first occurrence only
    First,
    /// Replace all occurrences
    All,
}

/// String replace constraint
#[derive(Debug, Clone)]
pub struct ReplaceConstraint {
    /// Result variable
    pub result: TermId,
    /// Source string variable
    pub source: TermId,
    /// Pattern to search for
    pub pattern: Pattern,
    /// Replacement string
    pub replacement: TermId,
    /// Replace mode
    pub mode: ReplaceMode,
    /// Origin term for conflict explanation
    pub origin: TermId,
}

/// Pattern for replacement
#[derive(Debug, Clone)]
pub enum Pattern {
    /// Literal string pattern
    Literal(TermId),
    /// Regex pattern
    Regex(Regex),
}

/// Replace constraint solver
#[derive(Debug)]
pub struct ReplaceSolver {
    /// Active replace constraints
    constraints: Vec<ReplaceConstraint>,
    /// String variable assignments
    assignments: FxHashMap<TermId, String>,
    /// Deduced replacements
    deductions: Vec<(TermId, String)>,
    /// Conflict clause (if any)
    conflict: Option<Vec<TermId>>,
}

impl ReplaceSolver {
    /// Create a new replace solver
    pub fn new() -> Self {
        Self {
            constraints: Vec::new(),
            assignments: FxHashMap::default(),
            deductions: Vec::new(),
            conflict: None,
        }
    }

    /// Add a replace constraint
    pub fn add_constraint(&mut self, constraint: ReplaceConstraint) {
        self.constraints.push(constraint);
    }

    /// Assign a value to a string variable
    pub fn assign(&mut self, var: TermId, value: String) {
        self.assignments.insert(var, value);
    }

    /// Propagate replace constraints
    pub fn propagate(&mut self) -> Result<Vec<(TermId, String)>> {
        self.deductions.clear();

        let constraints = self.constraints.clone();
        for constraint in &constraints {
            self.propagate_constraint(constraint)?;
        }

        Ok(self.deductions.clone())
    }

    /// Propagate a single replace constraint
    fn propagate_constraint(&mut self, constraint: &ReplaceConstraint) -> Result<()> {
        // Get source value
        let source_val = match self.assignments.get(&constraint.source) {
            Some(s) => s.clone(),
            None => return Ok(()), // Cannot propagate without source value
        };

        // Get replacement value
        let replacement_val = match self.assignments.get(&constraint.replacement) {
            Some(r) => r.clone(),
            None => return Ok(()), // Cannot propagate without replacement value
        };

        // Perform replacement based on pattern and mode
        let result_val = match &constraint.pattern {
            Pattern::Literal(pattern_var) => {
                let pattern_val = match self.assignments.get(pattern_var) {
                    Some(p) => p,
                    None => return Ok(()), // Cannot propagate without pattern value
                };

                match constraint.mode {
                    ReplaceMode::First => {
                        self.replace_first(&source_val, pattern_val, &replacement_val)
                    }
                    ReplaceMode::All => {
                        self.replace_all(&source_val, pattern_val, &replacement_val)
                    }
                }
            }
            Pattern::Regex(regex) => match constraint.mode {
                ReplaceMode::First => {
                    self.replace_regex_first(&source_val, regex, &replacement_val)?
                }
                ReplaceMode::All => self.replace_regex_all(&source_val, regex, &replacement_val)?,
            },
        };

        // Check if result already has an assignment
        if let Some(existing) = self.assignments.get(&constraint.result) {
            if existing != &result_val {
                self.conflict = Some(vec![constraint.origin]);
                return Err(NixieError::Internal("replace result conflict".to_string()));
            }
        } else {
            // Deduce result value
            self.deductions
                .push((constraint.result, result_val.clone()));
            self.assignments.insert(constraint.result, result_val);
        }

        Ok(())
    }

    /// Replace first occurrence of pattern with replacement
    fn replace_first(&self, source: &str, pattern: &str, replacement: &str) -> String {
        if pattern.is_empty() {
            // Empty pattern - prepend replacement
            format!("{}{}", replacement, source)
        } else if let Some(pos) = source.find(pattern) {
            let mut result = String::new();
            result.push_str(&source[..pos]);
            result.push_str(replacement);
            result.push_str(&source[pos + pattern.len()..]);
            result
        } else {
            // Pattern not found - return source unchanged
            source.to_string()
        }
    }

    /// Replace all non-overlapping occurrences of pattern with replacement
    ///
    /// The empty pattern is the asymmetric case in SMT-LIB: `str.replace_all`
    /// with `t = ""` is *defined* to leave the string unchanged (it cannot
    /// replace infinitely many empty occurrences), unlike `str.replace`, which
    /// prepends the replacement. This matches
    /// `ground_solver::eval`'s `eval_replace`.
    fn replace_all(&self, source: &str, pattern: &str, replacement: &str) -> String {
        if pattern.is_empty() {
            source.to_string()
        } else {
            source.replace(pattern, replacement)
        }
    }

    /// Replace first regex match with replacement
    fn replace_regex_first(
        &self,
        source: &str,
        regex: &Regex,
        replacement: &str,
    ) -> Result<String> {
        // Scan over Unicode scalars, not UTF-8 bytes: slicing a `&str` at an
        // arbitrary byte index panics on multi-byte input.
        let chars: Vec<char> = source.chars().collect();
        // Find first match
        if let Some(pos) = self.find_regex_match(&chars, regex, 0)? {
            let match_end = pos + self.match_length_at(&chars[pos..], regex)?;
            let mut result: String = chars[..pos].iter().collect();
            result.push_str(replacement);
            result.extend(chars[match_end..].iter());
            Ok(result)
        } else {
            // No match - return source unchanged
            Ok(source.to_string())
        }
    }

    /// Replace all regex matches with replacement
    fn replace_regex_all(&self, source: &str, regex: &Regex, replacement: &str) -> Result<String> {
        let chars: Vec<char> = source.chars().collect();
        let mut result = String::new();
        let mut pos = 0;

        while pos < chars.len() {
            if let Some(match_pos) = self.find_regex_match(&chars, regex, pos)? {
                let match_len = self.match_length_at(&chars[match_pos..], regex)?;

                // Append text before match
                result.extend(chars[pos..match_pos].iter());
                // Append replacement
                result.push_str(replacement);

                pos = match_pos + match_len;
                if match_len == 0 {
                    // Avoid infinite loop on empty matches: consume one scalar.
                    match chars.get(pos) {
                        Some(&c) => {
                            result.push(c);
                            pos += 1;
                        }
                        None => break,
                    }
                }
            } else {
                // No more matches
                result.extend(chars[pos..].iter());
                break;
            }
        }

        Ok(result)
    }

    /// Find the character position of a regex match starting from `offset`
    ///
    /// `chars` is the source string decoded into Unicode scalars; `offset` and
    /// the returned position are character indices into it.
    fn find_regex_match(
        &self,
        chars: &[char],
        regex: &Regex,
        offset: usize,
    ) -> Result<Option<usize>> {
        for i in offset..=chars.len() {
            if self.matches_regex_at(chars, regex, i) {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// Check if regex matches the suffix starting at character position `pos`
    fn matches_regex_at(&self, chars: &[char], regex: &Regex, pos: usize) -> bool {
        // Simplified regex matching - in production, use a full regex engine
        // For now, delegate to the regex's matches method on the suffix
        let suffix: String = chars[pos..].iter().collect();
        regex.matches(&suffix)
    }

    /// Get the length (in characters) of the longest regex match at the start
    /// of `chars`
    fn match_length_at(&self, chars: &[char], regex: &Regex) -> Result<usize> {
        // Try to find the longest match
        for len in (1..=chars.len()).rev() {
            let prefix: String = chars[..len].iter().collect();
            if regex.matches(&prefix) {
                return Ok(len);
            }
        }
        // Try empty match
        if regex.matches("") {
            Ok(0)
        } else {
            Err(NixieError::Internal(
                "regex match length not found".to_string(),
            ))
        }
    }

    /// Check for conflicts
    pub fn check(&self) -> Result<()> {
        if self.conflict.is_some() {
            return Err(NixieError::Internal(
                "replace constraint conflict".to_string(),
            ));
        }
        Ok(())
    }

    /// Get the conflict clause
    pub fn get_conflict(&self) -> Option<&[TermId]> {
        self.conflict.as_deref()
    }

    /// Statistics
    pub fn stats(&self) -> ReplaceSolverStats {
        ReplaceSolverStats {
            num_constraints: self.constraints.len(),
            num_assignments: self.assignments.len(),
            num_deductions: self.deductions.len(),
        }
    }
}

impl Default for ReplaceSolver {
    fn default() -> Self {
        Self::new()
    }
}

/// Statistics for replace solver
#[derive(Debug, Clone, Copy)]
pub struct ReplaceSolverStats {
    /// Number of replace constraints
    pub num_constraints: usize,
    /// Number of string assignments
    pub num_assignments: usize,
    /// Number of deduced values
    pub num_deductions: usize,
}

/// Replace operation builder
#[derive(Debug)]
pub struct ReplaceBuilder {
    source: Option<TermId>,
    pattern: Option<Pattern>,
    replacement: Option<TermId>,
    mode: ReplaceMode,
}

impl ReplaceBuilder {
    /// Create a new replace builder
    pub fn new() -> Self {
        Self {
            source: None,
            pattern: None,
            replacement: None,
            mode: ReplaceMode::First,
        }
    }

    /// Set the source string
    pub fn source(mut self, source: TermId) -> Self {
        self.source = Some(source);
        self
    }

    /// Set a literal pattern
    pub fn pattern(mut self, pattern: TermId) -> Self {
        self.pattern = Some(Pattern::Literal(pattern));
        self
    }

    /// Set a regex pattern
    pub fn pattern_regex(mut self, regex: Regex) -> Self {
        self.pattern = Some(Pattern::Regex(regex));
        self
    }

    /// Set the replacement string
    pub fn replacement(mut self, replacement: TermId) -> Self {
        self.replacement = Some(replacement);
        self
    }

    /// Set mode to replace all
    pub fn replace_all(mut self) -> Self {
        self.mode = ReplaceMode::All;
        self
    }

    /// Set mode to replace first
    pub fn replace_first(mut self) -> Self {
        self.mode = ReplaceMode::First;
        self
    }

    /// Build the replace constraint
    pub fn build(self, result: TermId, origin: TermId) -> Result<ReplaceConstraint> {
        let source = self
            .source
            .ok_or_else(|| NixieError::Internal("missing source".to_string()))?;
        let pattern = self
            .pattern
            .ok_or_else(|| NixieError::Internal("missing pattern".to_string()))?;
        let replacement = self
            .replacement
            .ok_or_else(|| NixieError::Internal("missing replacement".to_string()))?;

        Ok(ReplaceConstraint {
            result,
            source,
            pattern,
            replacement,
            mode: self.mode,
            origin,
        })
    }
}

impl Default for ReplaceBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Replace operation analyzer
#[derive(Debug)]
pub struct ReplaceAnalyzer {
    /// Occurrence count cache
    occurrence_cache: FxHashMap<(String, String), usize>,
}

impl ReplaceAnalyzer {
    /// Create a new replace analyzer
    pub fn new() -> Self {
        Self {
            occurrence_cache: FxHashMap::default(),
        }
    }

    /// Count non-overlapping occurrences of pattern in text
    ///
    /// The empty pattern occurs once at every character position plus once
    /// after the last character (character counts, per the module convention).
    pub fn count_occurrences(&mut self, text: &str, pattern: &str) -> usize {
        let key = (text.to_string(), pattern.to_string());
        if let Some(&count) = self.occurrence_cache.get(&key) {
            return count;
        }

        if pattern.is_empty() {
            let count = text.chars().count() + 1;
            self.occurrence_cache.insert(key, count);
            return count;
        }

        let mut count = 0;
        let mut pos = 0;
        while let Some(found) = text[pos..].find(pattern) {
            count += 1;
            pos += found + pattern.len();
        }

        self.occurrence_cache.insert(key, count);
        count
    }

    /// Compute the result length (in characters) after replacement
    ///
    /// All lengths are character counts. Occurrence data that cannot come from
    /// a real string (more pattern characters consumed than the source has)
    /// saturates at `0` rather than overflowing.
    pub fn compute_result_length(
        &mut self,
        source_len: usize,
        pattern_len: usize,
        replacement_len: usize,
        num_occurrences: usize,
    ) -> usize {
        if num_occurrences == 0 {
            source_len
        } else {
            source_len.saturating_sub(pattern_len * num_occurrences)
                + (replacement_len * num_occurrences)
        }
    }

    /// Estimate result length bounds (in characters) for replace operation
    pub fn estimate_result_bounds(
        &self,
        source_len: usize,
        pattern_len: usize,
        replacement_len: usize,
        mode: ReplaceMode,
    ) -> (usize, usize) {
        match mode {
            ReplaceMode::First => {
                // Replace at most one occurrence
                let min = if pattern_len > 0 && source_len >= pattern_len {
                    source_len - pattern_len + replacement_len
                } else {
                    source_len
                };
                let max = source_len.max(min);
                (min.min(source_len), max)
            }
            ReplaceMode::All => {
                // Replace all occurrences
                if pattern_len == 0 {
                    // Empty pattern - `str.replace_all` leaves the string
                    // unchanged (see `ReplaceSolver::replace_all`).
                    (source_len, source_len)
                } else {
                    // Non-empty pattern
                    let max_occurrences = source_len.checked_div(pattern_len).unwrap_or(0);
                    let min_len = source_len; // No replacements
                    let max_len = source_len - (pattern_len * max_occurrences)
                        + (replacement_len * max_occurrences);
                    (min_len.min(max_len), max_len.max(min_len))
                }
            }
        }
    }

    /// Check if a replacement is idempotent (applying twice gives same result)
    pub fn is_idempotent(&mut self, text: &str, pattern: &str, replacement: &str) -> bool {
        let first = if pattern.is_empty() {
            format!("{}{}", replacement, text)
        } else {
            text.replacen(pattern, replacement, 1)
        };

        let second = if pattern.is_empty() {
            format!("{}{}", replacement, first)
        } else {
            first.replacen(pattern, replacement, 1)
        };

        first == second
    }

    /// Find all non-overlapping occurrence positions, as character indices
    ///
    /// Positions count Unicode scalars, matching the rest of the string theory
    /// (`str.indexof` in `ground_solver::eval`); for ASCII input this is
    /// identical to the byte offsets.
    pub fn find_all_positions(&self, text: &str, pattern: &str) -> Vec<usize> {
        let text_chars: Vec<char> = text.chars().collect();
        if pattern.is_empty() {
            // Empty pattern matches at every position, including after the
            // last character.
            (0..=text_chars.len()).collect()
        } else {
            let pattern_chars: Vec<char> = pattern.chars().collect();
            let mut positions = Vec::new();
            if pattern_chars.len() > text_chars.len() {
                return positions;
            }
            let last = text_chars.len() - pattern_chars.len();
            let mut pos = 0;
            while pos <= last {
                if text_chars[pos..pos + pattern_chars.len()] == pattern_chars[..] {
                    positions.push(pos);
                    pos += pattern_chars.len();
                } else {
                    pos += 1;
                }
            }
            positions
        }
    }

    /// Check if pattern overlaps with itself
    ///
    /// True when some proper non-empty prefix of the pattern equals the suffix
    /// of the same character length. Compared scalar-by-scalar, so multi-byte
    /// patterns are handled correctly (and never sliced mid-character).
    pub fn pattern_has_overlap(&self, pattern: &str) -> bool {
        let chars: Vec<char> = pattern.chars().collect();
        if chars.len() <= 1 {
            return false;
        }

        for i in 1..chars.len() {
            if chars[..i] == chars[chars.len() - i..] {
                return true;
            }
        }
        false
    }
}

impl Default for ReplaceAnalyzer {
    fn default() -> Self {
        Self::new()
    }
}

/// Replace constraint generator
#[derive(Debug)]
pub struct ReplaceConstraintGen {
    /// Generated constraints
    constraints: Vec<ReplaceConstraint>,
    /// Next constraint ID
    next_id: usize,
}

impl ReplaceConstraintGen {
    /// Create a new constraint generator
    pub fn new() -> Self {
        Self {
            constraints: Vec::new(),
            next_id: 0,
        }
    }

    /// Generate a replace constraint
    pub fn generate(
        &mut self,
        result: TermId,
        source: TermId,
        pattern: Pattern,
        replacement: TermId,
        mode: ReplaceMode,
    ) -> TermId {
        let origin = TermId(self.next_id as u32);
        self.next_id += 1;

        let constraint = ReplaceConstraint {
            result,
            source,
            pattern,
            replacement,
            mode,
            origin,
        };

        self.constraints.push(constraint);
        origin
    }

    /// Get all generated constraints
    pub fn constraints(&self) -> &[ReplaceConstraint] {
        &self.constraints
    }

    /// Clear all constraints
    pub fn clear(&mut self) {
        self.constraints.clear();
    }
}

impl Default for ReplaceConstraintGen {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
