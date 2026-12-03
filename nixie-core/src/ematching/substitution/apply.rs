//! Iterative engine behind [`super::Substitution::apply`].
//!
//! # What this replaces
//!
//! `Substitution::apply_recursive` was a native `Result`-returning recursion
//! that spent one call frame per level of the term it walked. Its production
//! caller is [`crate::ematching::quantifier_inst::EmatchEngine::match_round`]
//! (reached from `Solver::check` via the E-matching round), which applies the
//! substitution to a *quantifier body* -- a term whose depth comes straight
//! from the input formula and is therefore unbounded. A deep enough body
//! overflowed the native stack and aborted the process.
//!
//! It is converted here to an explicit heap work list, so depth is bounded by
//! available memory rather than by the fixed native stack.
//!
//! # Why this does not delegate to [`crate::ast::TermManager::substitute`]
//!
//! `TermManager::substitute` is the workspace's canonical capture-avoiding
//! iterative substitution, and delegating to it was evaluated first. It does
//! not fit this caller:
//!
//! * **Key space.** `substitute` maps `TermId -> TermId`; a [`Substitution`]
//!   maps a variable *name* (`Spur`) to a term, and replaces every `Var` with
//!   that name whatever its sort. One name can denote several distinct `Var`
//!   `TermId`s (one per sort it was interned at), so the two key spaces are
//!   not in bijection: building the `TermId` map would mean scanning the whole
//!   manager for `Var` nodes on every application.
//! * **Shadowing granularity.** A binder shadows a name here (`vars.iter().
//!   any(|(v, _)| v == name)`), whereas `prepare_binder_subst` shadows on the
//!   `(name, sort)` pair. Delegating would let a same-name/different-sort
//!   binder stop shadowing, changing which occurrences get replaced.
//! * **Alpha-renaming.** `substitute` renames binders to avoid capture and so
//!   can return a body with freshly generated variable names. E-matching maps
//!   quantified variables to *ground* terms drawn from the term pool, which
//!   have no free variables to capture, so the rename never buys anything here
//!   and would only make instantiation lemmas differ syntactically from the
//!   terms the rest of the engine (fingerprints, the dedup cache) keys on.
//! * **Error channel.** `apply` reports a dangling `TermId` as
//!   [`NixieError::EmatchError`]; `substitute` has no error channel and returns
//!   such a term unchanged.
//!
//! So the walk is converted in place, reusing `substitute`'s structure: a
//! `Vec` work list of [`Step`]s, a scope arena ([`ApplyScope`]) so that each
//! binder body is resolved under its own effective substitution *and its own
//! memo cache*, and a `Combine` step pushed before the children it consumes.
//!
//! # Two fixes that come with the conversion
//!
//! * **Memoization.** The recursion had none, so a shared subterm was
//!   re-expanded once per path reaching it -- exponential on a DAG-shaped
//!   body, which is the normal shape of a term produced by a hash-consing
//!   manager. Each scope now memoizes by `TermId`.
//! * **No silent catch-all.** The recursion ended in `_ => Ok(term)`, which
//!   silently returned bit-vector, string, floating-point, datatype, `Let`,
//!   `Match`, `Xor`, `Mod` and `Distinct` nodes *unsubstituted*: an
//!   instantiation lemma with the quantified variable still free in it, i.e.
//!   a wrong formula handed to the solver. [`rebuild`] is exhaustive over
//!   `TermKind` with no catch-all arm, so a newly added variant fails to
//!   compile rather than being dropped.

use crate::ast::traversal::get_children;
use crate::ast::{TermId, TermKind, TermManager};
use crate::error::{NixieError, Result};
use crate::interner::Spur;
use crate::prelude::*;
use crate::sort::SortId;
use smallvec::SmallVec;

/// One substitution scope opened while walking a term: the name bindings in
/// force inside it, plus the memo cache for terms resolved under them.
///
/// A binder opens a fresh scope whose cache starts empty and is never shared
/// with its parent: whether a given `TermId` has already been substituted
/// depends on *which* bindings are in force, not on its identity alone.
struct ApplyScope {
    bindings: FxHashMap<Spur, TermId>,
    cache: FxHashMap<TermId, TermId>,
}

impl ApplyScope {
    /// `id`'s substituted value under this scope, or `id` itself when it has
    /// not been resolved (only ever queried after the resolving step has run,
    /// so the fallback is the structurally unreachable case).
    fn resolved(&self, id: TermId) -> TermId {
        self.cache.get(&id).copied().unwrap_or(id)
    }
}

/// One pending step of the iterative walk. `scope`/`body_scope` index the
/// scope arena threaded through [`apply_bindings`].
enum Step {
    /// Resolve `id` under `scopes[scope]`, scheduling its children and the
    /// matching combine step when it is not already resolved.
    Expand { id: TermId, scope: usize },
    /// Rebuild a non-binder node from its resolved children.
    Combine {
        id: TermId,
        scope: usize,
        kind: TermKind,
        sort: SortId,
    },
    /// Rebuild a `Forall` (`is_exists == false`) or `Exists` node.
    CombineQuantifier {
        id: TermId,
        scope: usize,
        sort: SortId,
        is_exists: bool,
        vars: SmallVec<[(Spur, SortId); 2]>,
        body: TermId,
        patterns: SmallVec<[SmallVec<[TermId; 2]>; 2]>,
        body_scope: usize,
    },
    /// Rebuild a `Let` node: bound values resolve in the outer scope, the
    /// body in `body_scope`.
    CombineLet {
        id: TermId,
        scope: usize,
        sort: SortId,
        bindings: SmallVec<[(Spur, TermId); 2]>,
        body: TermId,
        body_scope: usize,
    },
    /// Rebuild a `Match` node: the scrutinee resolves in the outer scope,
    /// each case body in its own scope. `kind` is the original
    /// `TermKind::Match` (carried whole so the case list can be cloned and
    /// patched without naming the private `MatchCase` type), and
    /// `body_scopes` runs parallel to its cases.
    CombineMatch {
        id: TermId,
        scope: usize,
        sort: SortId,
        kind: TermKind,
        body_scopes: SmallVec<[usize; 4]>,
    },
}

/// Apply `bindings` (variable name -> replacement term) to `term`.
///
/// Returns the original `TermId` for any node none of whose children changed,
/// preserving the structural sharing the recursive version provided.
pub(super) fn apply_bindings(
    bindings: &FxHashMap<Spur, TermId>,
    term: TermId,
    manager: &mut TermManager,
) -> Result<TermId> {
    let mut scopes: Vec<ApplyScope> = vec![ApplyScope {
        bindings: bindings.clone(),
        cache: FxHashMap::default(),
    }];
    let mut work: Vec<Step> = vec![Step::Expand { id: term, scope: 0 }];

    while let Some(step) = work.pop() {
        run_step(step, manager, &mut scopes, &mut work)?;
    }

    // `work` is empty, so the root's `Expand` (and any combine it scheduled)
    // has run: the root is resolved in scope 0.
    Ok(scopes[0].resolved(term))
}

/// Dispatch one [`Step`], possibly pushing further steps and scopes.
fn run_step(
    step: Step,
    manager: &mut TermManager,
    scopes: &mut Vec<ApplyScope>,
    work: &mut Vec<Step>,
) -> Result<()> {
    match step {
        Step::Expand { id, scope } => expand(id, scope, manager, scopes, work),

        Step::Combine {
            id,
            scope,
            kind,
            sort,
        } => {
            let result = rebuild(manager, &scopes[scope], id, kind, sort);
            scopes[scope].cache.insert(id, result);
            Ok(())
        }

        Step::CombineQuantifier {
            id,
            scope,
            sort,
            is_exists,
            vars,
            body,
            patterns,
            body_scope,
        } => {
            let new_body = scopes[body_scope].resolved(body);
            let new_patterns: SmallVec<[SmallVec<[TermId; 2]>; 2]> = patterns
                .iter()
                .map(|pattern| {
                    pattern
                        .iter()
                        .map(|&t| scopes[body_scope].resolved(t))
                        .collect()
                })
                .collect();
            let result = if new_body == body && new_patterns == patterns {
                id
            } else if is_exists {
                manager.intern(
                    TermKind::Exists {
                        vars,
                        body: new_body,
                        patterns: new_patterns,
                    },
                    sort,
                )
            } else {
                manager.intern(
                    TermKind::Forall {
                        vars,
                        body: new_body,
                        patterns: new_patterns,
                    },
                    sort,
                )
            };
            scopes[scope].cache.insert(id, result);
            Ok(())
        }

        Step::CombineLet {
            id,
            scope,
            sort,
            bindings,
            body,
            body_scope,
        } => {
            let new_bindings: SmallVec<[(Spur, TermId); 2]> = bindings
                .iter()
                .map(|&(name, value)| (name, scopes[scope].resolved(value)))
                .collect();
            let new_body = scopes[body_scope].resolved(body);
            let result = if new_body == body && new_bindings == bindings {
                id
            } else {
                manager.intern(
                    TermKind::Let {
                        bindings: new_bindings,
                        body: new_body,
                    },
                    sort,
                )
            };
            scopes[scope].cache.insert(id, result);
            Ok(())
        }

        Step::CombineMatch {
            id,
            scope,
            sort,
            kind,
            body_scopes,
        } => {
            let TermKind::Match {
                scrutinee,
                mut cases,
            } = kind
            else {
                // `CombineMatch` is only ever pushed from the `Match` arm of
                // `expand`, carrying that very node's kind.
                unreachable!("CombineMatch always carries a TermKind::Match");
            };
            let new_scrutinee = scopes[scope].resolved(scrutinee);
            let mut changed = new_scrutinee != scrutinee;
            for (case, &body_scope) in cases.iter_mut().zip(body_scopes.iter()) {
                let new_body = scopes[body_scope].resolved(case.body);
                changed |= new_body != case.body;
                case.body = new_body;
            }
            let result = if changed {
                manager.intern(
                    TermKind::Match {
                        scrutinee: new_scrutinee,
                        cases,
                    },
                    sort,
                )
            } else {
                id
            };
            scopes[scope].cache.insert(id, result);
            Ok(())
        }
    }
}

/// Expand step: resolve a leaf directly, or schedule a node's children plus
/// the combine step that consumes them.
fn expand(
    id: TermId,
    scope: usize,
    manager: &mut TermManager,
    scopes: &mut Vec<ApplyScope>,
    work: &mut Vec<Step>,
) -> Result<()> {
    if scopes[scope].cache.contains_key(&id) {
        return Ok(());
    }

    let (kind, sort) = match manager.get(id) {
        Some(term) => (term.kind.clone(), term.sort),
        None => {
            return Err(NixieError::EmatchError(format!(
                "Term {id:?} not found in manager"
            )));
        }
    };

    match kind {
        // A bound variable resolves to its replacement; anything else stays.
        TermKind::Var(name) => {
            let result = scopes[scope].bindings.get(&name).copied().unwrap_or(id);
            scopes[scope].cache.insert(id, result);
        }

        // Leaves: nothing to substitute into.
        TermKind::True
        | TermKind::False
        | TermKind::IntConst(_)
        | TermKind::RealConst(_)
        | TermKind::BitVecConst { .. }
        | TermKind::StringLit(_)
        | TermKind::FpLit { .. }
        | TermKind::FpPlusInfinity { .. }
        | TermKind::FpMinusInfinity { .. }
        | TermKind::FpPlusZero { .. }
        | TermKind::FpMinusZero { .. }
        | TermKind::FpNaN { .. } => {
            scopes[scope].cache.insert(id, id);
        }

        TermKind::Forall {
            vars,
            body,
            patterns,
        } => expand_quantifier(id, scope, sort, false, vars, body, patterns, scopes, work),
        TermKind::Exists {
            vars,
            body,
            patterns,
        } => expand_quantifier(id, scope, sort, true, vars, body, patterns, scopes, work),
        TermKind::Let { bindings, body } => {
            expand_let(id, scope, sort, bindings, body, scopes, work);
        }
        // Inlined rather than split into an `expand_match` helper: naming the
        // case type in a signature is impossible from here (`ast::term` is a
        // private module), so the case list stays behind type inference.
        TermKind::Match { scrutinee, cases } => {
            let mut body_scopes: SmallVec<[usize; 4]> = SmallVec::new();
            for case in &cases {
                let effective = unshadowed(&scopes[scope].bindings, |name| {
                    case.bindings.contains(&name)
                });
                body_scopes.push(scopes.len());
                scopes.push(ApplyScope {
                    bindings: effective,
                    cache: FxHashMap::default(),
                });
            }
            let pending: SmallVec<[(TermId, usize); 4]> = cases
                .iter()
                .map(|case| case.body)
                .zip(body_scopes.iter().copied())
                .collect();

            work.push(Step::CombineMatch {
                id,
                scope,
                sort,
                kind: TermKind::Match { scrutinee, cases },
                body_scopes,
            });

            if !scopes[scope].cache.contains_key(&scrutinee) {
                work.push(Step::Expand {
                    id: scrutinee,
                    scope,
                });
            }
            for (body, body_scope) in pending {
                if !scopes[body_scope].cache.contains_key(&body) {
                    work.push(Step::Expand {
                        id: body,
                        scope: body_scope,
                    });
                }
            }
        }

        other => {
            let children = get_children(&other);
            // `work` is LIFO: the combine step goes on first so that it sits
            // *below* the children and only runs once they are all resolved.
            work.push(Step::Combine {
                id,
                scope,
                kind: other,
                sort,
            });
            for &child in children.iter().rev() {
                if !scopes[scope].cache.contains_key(&child) {
                    work.push(Step::Expand { id: child, scope });
                }
            }
        }
    }

    Ok(())
}

/// Bindings still in force inside a binder that binds `names`: every mapping
/// whose variable name is not shadowed by one of them.
fn unshadowed(
    outer: &FxHashMap<Spur, TermId>,
    names: impl Fn(Spur) -> bool,
) -> FxHashMap<Spur, TermId> {
    outer
        .iter()
        .filter(|(name, _)| !names(**name))
        .map(|(&name, &value)| (name, value))
        .collect()
}

/// Expand a `Forall`/`Exists` node: open a scope for the body and its trigger
/// patterns (which are siblings of the body, in the same binder scope) under
/// the unshadowed bindings.
fn expand_quantifier(
    id: TermId,
    scope: usize,
    sort: SortId,
    is_exists: bool,
    vars: SmallVec<[(Spur, SortId); 2]>,
    body: TermId,
    patterns: SmallVec<[SmallVec<[TermId; 2]>; 2]>,
    scopes: &mut Vec<ApplyScope>,
    work: &mut Vec<Step>,
) {
    let effective = unshadowed(&scopes[scope].bindings, |name| {
        vars.iter().any(|(v, _)| *v == name)
    });
    let body_scope = scopes.len();
    scopes.push(ApplyScope {
        bindings: effective,
        cache: FxHashMap::default(),
    });

    work.push(Step::CombineQuantifier {
        id,
        scope,
        sort,
        is_exists,
        vars,
        body,
        patterns: patterns.clone(),
        body_scope,
    });

    if !scopes[body_scope].cache.contains_key(&body) {
        work.push(Step::Expand {
            id: body,
            scope: body_scope,
        });
    }
    for pattern in &patterns {
        for &t in pattern {
            if !scopes[body_scope].cache.contains_key(&t) {
                work.push(Step::Expand {
                    id: t,
                    scope: body_scope,
                });
            }
        }
    }
}

/// Expand a `Let` node: bound values belong to the outer scope, the body to a
/// scope where the let-bound names are shadowed away.
fn expand_let(
    id: TermId,
    scope: usize,
    sort: SortId,
    bindings: SmallVec<[(Spur, TermId); 2]>,
    body: TermId,
    scopes: &mut Vec<ApplyScope>,
    work: &mut Vec<Step>,
) {
    let effective = unshadowed(&scopes[scope].bindings, |name| {
        bindings.iter().any(|(n, _)| *n == name)
    });
    let body_scope = scopes.len();
    scopes.push(ApplyScope {
        bindings: effective,
        cache: FxHashMap::default(),
    });

    work.push(Step::CombineLet {
        id,
        scope,
        sort,
        bindings: bindings.clone(),
        body,
        body_scope,
    });

    for &(_, value) in &bindings {
        if !scopes[scope].cache.contains_key(&value) {
            work.push(Step::Expand { id: value, scope });
        }
    }
    if !scopes[body_scope].cache.contains_key(&body) {
        work.push(Step::Expand {
            id: body,
            scope: body_scope,
        });
    }
}

/// Rebuild a non-binder node from its already-resolved children.
///
/// Returns `id` unchanged when no child changed -- the structural sharing the
/// recursive version's `if changed { .. } else { Ok(term) }` arms provided,
/// applied uniformly rather than per variant.
///
/// The rebuild itself is [`TermManager::rebuild_children_with`], which this
/// used to carry as a verbatim copy (663 lines, the two differing only in
/// `self.` versus `manager.` and in arms no child reaches: leaves and the
/// empty set / bag have no child and return above, and a `BvConcat` whose
/// rebuild would be ill-typed keeps the original node either way). Its match
/// is exhaustive with no catch-all: the retired recursion's `_ => Ok(term)`
/// arm silently returned bit-vector, string, floating-point, datatype, `Xor`,
/// `Mod` and `Distinct` nodes *unsubstituted*, which for an E-matching
/// instantiation means emitting a lemma in which the quantified variable is
/// still free. Listing every variant makes a newly added one a compile error
/// instead of a fresh instance of that bug. Binders never come this far: they
/// open their own scope in `expand` and are rebuilt by a dedicated
/// `Combine*` step.
fn rebuild(
    manager: &mut TermManager,
    scope: &ApplyScope,
    id: TermId,
    kind: TermKind,
    sort: SortId,
) -> TermId {
    let children = get_children(&kind);
    if children.iter().all(|&child| scope.resolved(child) == child) {
        return id;
    }
    manager.rebuild_children_with(kind, sort, |t| scope.resolved(t))
}
