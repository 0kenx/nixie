//! String model synthesis and completion through [`ModelSink`].
//!
//! Turns a verified ground string assignment into model entries and completes
//! string variables left open by the search with EUF-class values or globally
//! fresh string literals (ADR 0027, ADR 0030).

use crate::euf::EufSolver;
use crate::goal::{Goal, ModelSink};
use crate::prelude::*;
use crate::string::solve_ground_string_model;
use nixie_core::ast::{TermId, TermKind, TermManager};

/// Decide the ground string fragment by constructing and verifying a concrete
/// model, writing every verified assignment into `sink`.
///
/// Returns `true` only when every assertion evaluates to `true` under the
/// assignment; returns `false` leaving `sink` untouched otherwise.
pub fn ground_string_model_sat(
    assertions: &[TermId],
    sink: &mut dyn ModelSink,
    manager: &mut TermManager,
) -> bool {
    let Some(assignment) = solve_ground_string_model(manager, assertions) else {
        return false;
    };
    for (term, value) in assignment {
        let value_term = manager.mk_string_lit(&value);
        sink.set(term, value_term);
    }
    true
}

/// Fill in the string part of a candidate model built by the CDCL(T) core.
///
/// Existing entries in `sink` are never overwritten.
pub fn extract_string_model(
    assertions: &[TermId],
    euf: &EufSolver,
    sink: &mut dyn ModelSink,
    manager: &mut TermManager,
) {
    let goal = Goal::new(assertions);
    if !goal.has_string_sorted_var(manager) {
        return;
    }
    if let Some(assignment) = solve_ground_string_model(manager, assertions) {
        for (term, value) in assignment {
            if sink.get(term).is_none() {
                let value_term = manager.mk_string_lit(&value);
                sink.set(term, value_term);
            }
        }
        return;
    }
    let forced: Vec<(TermId, String)> = goal
        .forced_string_values(manager)
        .into_iter()
        .filter(|(term, _)| matches!(manager.get(*term).map(|t| &t.kind), Some(TermKind::Var(_))))
        .collect();
    for (term, value) in forced {
        if sink.get(term).is_none() {
            let value_term = manager.mk_string_lit(&value);
            sink.set(term, value_term);
        }
    }
    complete_string_model(assertions, euf, sink, manager);
}

/// Assign a value to every still-unassigned string-sorted variable in
/// `assertions`: the EUF class's value where the class has one, and otherwise
/// a globally fresh string literal.
fn complete_string_model(
    assertions: &[TermId],
    euf: &EufSolver,
    sink: &mut dyn ModelSink,
    manager: &mut TermManager,
) {
    let goal = Goal::new(assertions);
    let mut literals: FxHashSet<String> = FxHashSet::default();
    let mut open_vars: Vec<TermId> = Vec::new();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        let Some(term_data) = manager.get(term) else {
            continue;
        };
        match &term_data.kind {
            TermKind::StringLit(s) => {
                literals.insert(s.clone());
            }
            TermKind::Var(_)
                if goal.is_string_sorted(term, manager) && sink.get(term).is_none() =>
            {
                open_vars.push(term);
            }
            _ => {}
        }
        nixie_core::ast::traversal::structural_children(&term_data.kind, &mut stack);
    }
    if open_vars.is_empty() {
        return;
    }
    open_vars.sort_unstable_by_key(|t| t.0);
    open_vars.dedup();
    let mut class_of: FxHashMap<TermId, u32> = FxHashMap::default();
    let mut class_value: FxHashMap<u32, String> = FxHashMap::default();
    let mut root_of = |term: TermId| -> Option<u32> {
        match class_of.get(&term) {
            Some(c) => Some(*c),
            None => {
                let node = euf.term_to_node(term)?;
                let root = euf.find_immutable(node);
                class_of.insert(term, root);
                Some(root)
            }
        }
    };
    for (&term, &value) in sink.assignments().iter() {
        if !goal.is_string_sorted(term, manager) {
            continue;
        }
        if let Some(TermKind::StringLit(s)) = manager.get(value).map(|t| &t.kind)
            && let Some(root) = root_of(term)
        {
            class_value.entry(root).or_insert_with(|| s.clone());
        }
    }
    for term in visited.iter().copied() {
        if let Some(TermKind::StringLit(s)) = manager.get(term).map(|t| &t.kind).cloned()
            && let Some(root) = root_of(term)
        {
            class_value.entry(root).or_insert_with(|| s);
        }
    }
    let mut counter = 0usize;
    for var in open_vars {
        let value = match root_of(var).and_then(|r| class_value.get(&r).cloned()) {
            Some(v) => v,
            None => {
                let mut candidate = format!("@unconstrained_str_{counter}");
                while literals.contains(&candidate) {
                    counter += 1;
                    candidate = format!("@unconstrained_str_{counter}");
                }
                literals.insert(candidate.clone());
                counter += 1;
                if let Some(root) = root_of(var) {
                    class_value.insert(root, candidate.clone());
                }
                candidate
            }
        };
        let value_term = manager.mk_string_lit(&value);
        sink.set_default(var, value_term);
    }
}
