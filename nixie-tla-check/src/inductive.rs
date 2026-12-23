//! The solver's part in a state search: which invariants are 1-inductive, asked
//! once a search has shown itself long.

use nixie_tla::KeraRef;
use nixie_tla_syntax::{LoadedSpec, Module, TlcConfig};

use crate::bmc::{Bmc, Induction, SpecRoles};
use crate::explicit::{self, Proved, Spec};

/// Which state invariants the solver proved 1-inductive, and which are left
/// to the search.
#[derive(Debug, Default)]
pub struct Inductive {
    /// Each invariant proved.
    pub proved: Vec<Proved>,
    /// The invariants left to the search, in their order.
    pub remaining: Vec<String>,
    /// What the solver said of each invariant left, and why nothing was
    /// asked when nothing was.
    pub notes: Vec<String>,
}

/// Ask the solver's 1-induction of the state invariants of `prepared`, the
/// specification as the search lowers it ([`Bmc::induction_step_of`]):
/// no transition out of a state that satisfies the invariant and the
/// constraints ends in one that violates it.
///
/// The base case is not asked of the solver. `Init`'s states are a
/// handful, and the search enumerates and checks them; so they are
/// enumerated and evaluated here, as the search will, and an invariant
/// that fails in one is not asked. The solver's base query was the dearer
/// of the two on the corpus: the one that ran out of its budget on
/// ChangRoberts.
///
/// Each invariant left is asked alone first; then all of them together,
/// since one may be inductive only under another. An `Unsat` is a proof
/// that the invariant holds of every reachable state – the search walks
/// states reachable under the same `Init`, `Next` and constraints, and has
/// found the initial ones sound – and it leaves the search. A refutation,
/// an encoding the solver declines or cannot take or a budget that ends
/// leave it there. After a query the budget ends, no other is asked: the
/// step is the same `Next` for every invariant, and what the solver could
/// not decide in one it will not decide in the next. The proof rests on
/// the bounded checker's encoder, as its own unbounded results do.
///
/// # Errors
///
/// Not returned: everything that goes wrong is a note, and the invariant
/// stays with the search.
pub fn inductive(
    prepared: &Spec,
    spec: &LoadedSpec,
    root: &Module,
    roles: &SpecRoles<'_>,
    config: &TlcConfig,
) -> Inductive {
    let names = prepared.state_invariant_names();
    let mut out = Inductive {
        remaining: names.clone(),
        ..Inductive::default()
    };
    if names.is_empty() {
        out.notes
            .push("there is no state invariant to ask of".to_string());
        return out;
    }
    // ======== the base case, by evaluation ========
    let base = explicit::sound_at_start(prepared, &mut out.notes);
    let candidates = match base {
        Ok(c) => c,
        Err(e) => {
            out.notes.push(format!(
                "the initial states could not be enumerated ({e}): nothing is asked"
            ));
            return out;
        }
    };
    if candidates.is_empty() {
        out.remaining.retain(|n| {
            !names.iter().any(|m| {
                m == n
                    && !out
                        .notes
                        .iter()
                        .any(|note| note.starts_with(&format!("`{m}` fails")))
            })
        });
        return out;
    }
    // ======== the inductive step, by the solver ========
    let owned: Vec<&str> = candidates.iter().map(|(n, _)| n.as_str()).collect();
    let roles = SpecRoles {
        init: roles.init.clone(),
        next: roles.next.clone(),
        inv: &owned,
        constraints: roles.constraints,
        subscript: roles.subscript.clone(),
    };
    let mut tm = nixie_core::TermManager::new();
    let mut bmc = match Bmc::prepare_spec(spec, root, roles, config, &mut tm) {
        Ok(b) => b,
        Err(e) => {
            out.notes
                .push(format!("the solver could not take the specification: {e}"));
            out.remaining = names
                .iter()
                .filter(|n| {
                    !out.notes
                        .iter()
                        .any(|note| note.starts_with(&format!("`{n}` fails")))
                })
                .cloned()
                .collect();
            return out;
        }
    };
    let invs: Vec<(String, KeraRef)> = bmc.invariants().to_vec();
    if invs.len() != candidates.len() {
        out.notes.push(format!(
            "the solver took {} of the {} state invariants left",
            invs.len(),
            candidates.len()
        ));
    }
    let mut rest: Vec<(String, KeraRef)> = Vec::new();
    let mut over = false;
    let mut unencodable = false;
    for (name, term) in invs.iter().cloned() {
        let asked = (name.clone(), term.clone());
        let raw = bmc.induction_step_of(&[asked], &mut tm);
        match raw.map(|a| a.answer) {
            Ok(Induction::Holds) => out.proved.push(Proved {
                name,
                with: Vec::new(),
            }),
            Ok(Induction::Refuted) => {
                out.notes.push(format!(
                    "`{name}` is not 1-inductive: a state satisfies it from which a step \
                     leaves it – the search checks it"
                ));
                rest.push((name, term));
            }
            Ok(Induction::Undecided) => {
                out.notes.push(format!(
                    "`{name}`: the solver could not decide its 1-induction within the \
                     budget – the search checks it, and no other invariant is asked"
                ));
                rest.push((name, term));
                over = true;
                break;
            }
            Ok(Induction::Declined(why)) => {
                out.notes.push(format!(
                    "`{name}`: {why} – the search checks it, and no other is asked"
                ));
                rest.push((name, term));
                over = true;
                break;
            }
            Err(e) => {
                out.notes.push(format!(
                    "`{name}` could not be encoded ({e}) – the search checks it"
                ));
                rest.push((name, term));
                unencodable = true;
            }
        }
    }
    let failed_base: Vec<String> = names
        .iter()
        .filter(|n| {
            out.notes
                .iter()
                .any(|note| note.starts_with(&format!("`{n}` fails")))
        })
        .cloned()
        .collect();
    let left_names = |rest: &[(String, KeraRef)]| -> Vec<String> {
        let mut left: Vec<String> = rest.iter().map(|(n, _)| n.clone()).collect();
        left.extend(failed_base.iter().cloned());
        left.sort_by(|a, b| {
            names
                .iter()
                .position(|n| n == a)
                .cmp(&names.iter().position(|n| n == b))
        });
        left
    };
    if over || unencodable {
        out.remaining = left_names(&rest);
        return out;
    }
    // Together, all of them: an invariant may be inductive only under
    // another, and one proved alone is still a hypothesis worth having.
    // With one invariant there is nothing new to ask.
    if invs.len() >= 2 {
        let all: Vec<String> = invs.iter().map(|(n, _)| n.clone()).collect();
        match bmc.induction_step_of(&invs, &mut tm).map(|a| a.answer) {
            Ok(Induction::Holds) => {
                for (name, _) in rest.drain(..) {
                    let with: Vec<String> = all.iter().filter(|n| **n != name).cloned().collect();
                    out.proved.push(Proved { name, with });
                }
            }
            Ok(Induction::Refuted) => {
                if rest.len() != invs.len() {
                    out.notes.push(format!(
                        "and the {} left are not 1-inductive together either",
                        rest.len()
                    ));
                }
            }
            Ok(Induction::Undecided) => out.notes.push(format!(
                "the {} left: the solver could not decide their 1-induction together \
                 within the budget",
                rest.len()
            )),
            Ok(Induction::Declined(why)) => {
                out.notes.push(format!("the {} left: {why}", rest.len()))
            }
            Err(e) => out.notes.push(format!(
                "the {} left could not be encoded together ({e})",
                rest.len()
            )),
        }
    }
    out.remaining = left_names(&rest);
    out
}
