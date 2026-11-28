//! QDIMACS (Quantified Boolean Formula) reading and writing: the quantifier
//! prefix and the matrix, beside the CNF reader in the parent module so the
//! workspace has one DIMACS family reader (issues #62, #63).

use std::io::{BufRead, Write};

/// Quantifier type for QDIMACS
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quantifier {
    /// Universal quantifier (forall)
    Universal,
    /// Existential quantifier (exists)
    Existential,
}

/// Quantifier prefix entry
#[derive(Debug, Clone)]
pub struct QuantifierBlock {
    /// Type of quantifier
    pub quantifier: Quantifier,
    /// Variables in this quantifier block
    pub variables: Vec<usize>,
}

/// Represents a QDIMACS (Quantified Boolean Formula) problem
#[derive(Debug, Clone)]
pub struct QDimacsCnf {
    /// Number of variables
    pub num_vars: usize,
    /// Quantifier prefix (alternating quantifiers)
    pub quantifiers: Vec<QuantifierBlock>,
    /// Clauses (each clause is a vector of literals)
    pub clauses: Vec<Vec<i32>>,
    /// Comments from the file
    pub comments: Vec<String>,
}

impl QDimacsCnf {
    /// Create a new empty QDIMACS CNF problem
    #[allow(dead_code)]
    pub fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            quantifiers: Vec::new(),
            clauses: Vec::new(),
            comments: Vec::new(),
        }
    }

    /// Parse QDIMACS from a reader
    ///
    /// Quantifier blocks (`a ...`/`e ...`) are always exactly one line per
    /// the QDIMACS spec, so those are still parsed line-by-line. Clauses,
    /// however, are 0-terminated and may span multiple lines just like in
    /// plain DIMACS (see [`super::DimacsCnf::parse`]), so the clause body is
    /// tokenized as a single literal stream and split on `0` terminators
    /// rather than treated as one clause per line.
    pub fn parse<R: BufRead>(reader: R) -> Result<Self, String> {
        let mut num_vars = 0usize;
        let mut num_clauses_expected = 0usize;
        let mut quantifiers = Vec::new();
        let mut comments = Vec::new();
        let mut problem_line_found = false;
        let mut body_tokens: Vec<i32> = Vec::new();

        for line in reader.lines() {
            let line = line.map_err(|e| format!("Failed to read line: {}", e))?;
            let trimmed = line.trim();

            if trimmed.is_empty() {
                continue;
            }

            if let Some(stripped) = trimmed.strip_prefix('c') {
                // Comment line
                comments.push(stripped.trim().to_string());
                continue;
            }

            if trimmed.starts_with("p cnf") {
                // Problem line: p cnf <num_vars> <num_clauses>
                let parts: Vec<&str> = trimmed.split_whitespace().collect();
                if parts.len() != 4 {
                    return Err(format!("Invalid problem line: {}", trimmed));
                }

                num_vars = parts[2]
                    .parse()
                    .map_err(|_| format!("Invalid number of variables: {}", parts[2]))?;
                num_clauses_expected = parts[3]
                    .parse()
                    .map_err(|_| format!("Invalid number of clauses: {}", parts[3]))?;
                problem_line_found = true;
                continue;
            }

            if !problem_line_found {
                return Err("Quantifier or clause found before problem line".to_string());
            }

            // Check for quantifier lines (a or e)
            if trimmed.starts_with('a') || trimmed.starts_with('e') {
                let quantifier = if trimmed.starts_with('a') {
                    Quantifier::Universal
                } else {
                    Quantifier::Existential
                };

                let vars: Result<Vec<i32>, _> = trimmed[1..]
                    .split_whitespace()
                    .map(|s| s.parse::<i32>())
                    .collect();

                let mut vars =
                    vars.map_err(|e| format!("Invalid variable in quantifier line: {}", e))?;

                // Remove trailing zero if present
                if vars.last() == Some(&0) {
                    vars.pop();
                }

                // Convert to usize and validate
                let variables: Result<Vec<usize>, String> = vars
                    .into_iter()
                    .map(|v| {
                        if v <= 0 {
                            Err(format!("Invalid variable in quantifier: {}", v))
                        } else {
                            let var = v as usize;
                            if var > num_vars {
                                Err(format!("Variable {} exceeds num_vars {}", var, num_vars))
                            } else {
                                Ok(var)
                            }
                        }
                    })
                    .collect();

                quantifiers.push(QuantifierBlock {
                    quantifier,
                    variables: variables?,
                });
                continue;
            }

            // Clause body line: accumulate tokens; clause boundaries are
            // resolved after the loop by `0` terminators, not line breaks.
            for tok in trimmed.split_whitespace() {
                let lit: i32 = tok
                    .parse()
                    .map_err(|_| format!("Invalid literal in clause: {}", tok))?;
                body_tokens.push(lit);
            }
        }

        if !problem_line_found {
            return Err("No problem line found in QDIMACS file".to_string());
        }

        let mut clauses: Vec<Vec<i32>> = Vec::new();
        let mut current: Vec<i32> = Vec::new();
        for tok in body_tokens {
            if tok == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                let var = tok.unsigned_abs() as usize;
                if var > num_vars {
                    return Err(format!(
                        "Literal {} refers to variable {}, but only {} variables declared",
                        tok, var, num_vars
                    ));
                }
                current.push(tok);
            }
        }
        if !current.is_empty() {
            return Err(format!(
                "Unterminated clause: literals {:?} are missing a trailing 0",
                current
            ));
        }

        if clauses.len() != num_clauses_expected {
            return Err(format!(
                "Expected {} clauses but found {}",
                num_clauses_expected,
                clauses.len()
            ));
        }

        Ok(Self {
            num_vars,
            quantifiers,
            clauses,
            comments,
        })
    }

    /// Write QDIMACS to a writer
    #[allow(dead_code)]
    pub fn write<W: Write>(&self, mut writer: W) -> Result<(), String> {
        // Write comments
        for comment in &self.comments {
            writeln!(writer, "c {}", comment)
                .map_err(|e| format!("Failed to write comment: {}", e))?;
        }

        // Write problem line
        writeln!(writer, "p cnf {} {}", self.num_vars, self.clauses.len())
            .map_err(|e| format!("Failed to write problem line: {}", e))?;

        // Write quantifiers
        for block in &self.quantifiers {
            let prefix = match block.quantifier {
                Quantifier::Universal => 'a',
                Quantifier::Existential => 'e',
            };

            write!(writer, "{}", prefix)
                .map_err(|e| format!("Failed to write quantifier: {}", e))?;

            for &var in &block.variables {
                write!(writer, " {}", var)
                    .map_err(|e| format!("Failed to write variable: {}", e))?;
            }
            writeln!(writer, " 0").map_err(|e| format!("Failed to write quantifier end: {}", e))?;
        }

        // Write clauses
        for clause in &self.clauses {
            for &lit in clause {
                write!(writer, "{} ", lit)
                    .map_err(|e| format!("Failed to write literal: {}", e))?;
            }
            writeln!(writer, "0").map_err(|e| format!("Failed to write clause end: {}", e))?;
        }

        Ok(())
    }
}
