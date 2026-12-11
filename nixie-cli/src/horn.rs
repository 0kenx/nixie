//! `(set-logic HORN)`: constrained Horn clauses through `nixie-spacer`
//! (issue #207).
//!
//! An SMT-LIB script whose logic is `HORN` – the CHC-COMP format, and what
//! z3 routes to Spacer on its own – is not a satisfiability query the
//! CDCL(T) stack can answer: its `forall`-closed clauses over uninterpreted
//! predicates ask whether an interpretation of the predicates exists. The
//! script is parsed into a [`ChcSystem`](nixie_spacer::ChcSystem) and
//! solved by [`Spacer`].
//!
//! The verdict is the one SMT-LIB and CHC-COMP give the script: `sat` when
//! an interpretation exists (Spacer proved the system safe), `unsat` when a
//! derivation of `false` exists (a counterexample), `unknown` when Spacer
//! gave up or the clauses use something the parser does not take. One
//! verdict is printed whatever the script's other commands; `get-model`
//! is not answered.

use nixie_core::TermManager;
use nixie_core::smtlib::format_string_literal;
use nixie_spacer::{ChcCompError, ChcCompParser, Spacer, SpacerError, SpacerResult};

/// Whether `script`'s first `set-logic` command names `HORN`.
///
/// Only the first command counts, as for any SMT-LIB logic; comments are
/// skipped so a commented-out `(set-logic HORN)` does not select the route.
pub(crate) fn is_horn(script: &str) -> bool {
    let mut tokens = Tokens::new(script);
    while let Some(tok) = tokens.next() {
        if tok == "(" && tokens.next() == Some("set-logic") {
            return tokens.next() == Some("HORN");
        }
    }
    false
}

/// Solve a HORN script and render the line the CLI prints.
pub(crate) fn solve_horn(script: &str) -> String {
    let mut terms = TermManager::new();
    let system = match ChcCompParser::new(&mut terms).parse(script) {
        Ok(system) => system,
        // A clause shape or sort the parser does not take is a limit of
        // this solver, not an error in the input.
        Err(ChcCompError::Unsupported(what)) => {
            tracing::warn!(target: "nixie::horn", "unsupported CHC input: {what}");
            return "unknown".to_string();
        }
        Err(e) => return error_line(&format!("HORN: {e}")),
    };
    let mut spacer = Spacer::new(&mut terms, &system);
    match spacer.solve() {
        Ok(SpacerResult::Safe) => "sat".to_string(),
        Ok(SpacerResult::Unsafe) => "unsat".to_string(),
        Ok(SpacerResult::Unknown) => "unknown".to_string(),
        // No query clause: every predicate interpreted as `true` satisfies
        // every clause.
        Err(SpacerError::NoQuery | SpacerError::EmptySystem) => "sat".to_string(),
        Err(e) => error_line(&format!("HORN: {e}")),
    }
}

fn error_line(message: &str) -> String {
    format!("(error {})", format_string_literal(message))
}

/// The tokens `is_horn` needs: parentheses and atoms, with `;` comments,
/// string literals and `|quoted|` symbols stepped over.
struct Tokens<'a> {
    rest: &'a str,
}

impl<'a> Tokens<'a> {
    fn new(text: &'a str) -> Self {
        Self { rest: text }
    }

    fn next(&mut self) -> Option<&'a str> {
        loop {
            self.rest = self.rest.trim_start();
            let c = self.rest.chars().next()?;
            match c {
                ';' => {
                    let end = self.rest.find('\n').unwrap_or(self.rest.len());
                    self.rest = &self.rest[end..];
                }
                '(' | ')' => {
                    let (tok, rest) = self.rest.split_at(1);
                    self.rest = rest;
                    return Some(tok);
                }
                '"' | '|' => {
                    // Skip to the closing delimiter (`""` inside a string is
                    // an escaped quote, which two consecutive skips cover).
                    let end = self.rest[1..].find(c).map_or(self.rest.len(), |i| i + 2);
                    let (tok, rest) = self.rest.split_at(end);
                    self.rest = rest;
                    return Some(tok);
                }
                _ => {
                    let end = self
                        .rest
                        .find(|ch: char| ch.is_whitespace() || matches!(ch, '(' | ')' | ';'))
                        .unwrap_or(self.rest.len());
                    let (tok, rest) = self.rest.split_at(end);
                    self.rest = rest;
                    return Some(tok);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
