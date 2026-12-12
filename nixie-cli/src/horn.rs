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

use core::time::Duration;
use nixie_core::TermManager;
use nixie_core::smtlib::format_string_literal;
use nixie_spacer::{ChcCompError, ChcCompParser, Spacer, SpacerError, SpacerResult};

/// The logic named by `script`'s first top-level `(set-logic …)` command, if any.
///
/// Tracks parenthesis nesting depth so a `(set-logic HORN)` embedded inside a
/// metadata s-expression (e.g. `(set-info :source (set-logic HORN))`) does not
/// select the route; comments, string literals and `|quoted|` symbols are
/// stepped over.
fn first_set_logic(script: &str) -> Option<&str> {
    let mut tokens = Tokens::new(script);
    let mut depth: usize = 0;
    while let Some(tok) = tokens.next() {
        match tok {
            "(" => {
                if depth == 0 {
                    depth = 1;
                    match tokens.next()? {
                        "set-logic" => {
                            let logic = tokens.next()?;
                            if logic != "(" && logic != ")" {
                                return Some(logic);
                            }
                            if logic == "(" {
                                depth += 1;
                            } else {
                                depth = depth.saturating_sub(1);
                            }
                        }
                        "(" => depth += 1,
                        ")" => depth = 0,
                        _ => {}
                    }
                } else {
                    depth += 1;
                }
            }
            ")" => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    None
}

/// Whether `script` selects the HORN route on its own (its first top-level
/// `set-logic` names `HORN`).
#[cfg(test)]
pub(crate) fn is_horn(script: &str) -> bool {
    is_horn_with_logic(script, None)
}

/// Whether `script` combined with an optional CLI/request `--logic` selects
/// the HORN route (`spec/system/cli.md` §3.2: a script's own `set-logic`
/// replaces `--logic`).
pub(crate) fn is_horn_with_logic(script: &str, default_logic: Option<&str>) -> bool {
    match first_set_logic(script) {
        Some(logic) => logic == "HORN",
        None => default_logic == Some("HORN"),
    }
}

/// Solve a HORN script with an optional cooperative wall-clock timeout in
/// milliseconds, and render the line the CLI prints.
pub(crate) fn solve_horn_with_timeout(script: &str, timeout_ms: Option<u64>) -> String {
    solve_horn_with_limits(script, timeout_ms, None)
}

pub(crate) fn solve_horn_with_limits(
    script: &str,
    timeout_ms: Option<u64>,
    interrupt: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
) -> String {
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
    if let Some(ms) = timeout_ms.filter(|&ms| ms > 0) {
        spacer.set_deadline(std::time::Instant::now().checked_add(Duration::from_millis(ms)));
    }
    if let Some(flag) = interrupt {
        spacer.set_interrupt(flag);
    }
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

/// Solve a HORN script without a deadline and render the line the CLI prints.
#[cfg(test)]
pub(crate) fn solve_horn(script: &str) -> String {
    solve_horn_with_timeout(script, None)
}

fn error_line(message: &str) -> String {
    format!("(error {})", format_string_literal(message))
}

/// The tokens `first_set_logic` needs: parentheses and atoms, with `;`
/// comments, string literals and `|quoted|` symbols stepped over.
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
                        .find(|ch: char| {
                            ch.is_whitespace() || matches!(ch, '(' | ')' | ';' | '"' | '|')
                        })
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
