//! Exact bounded cardinalities and exhaustive small array-index domains.

use super::ArrayStructure;
use crate::prelude::*;
use crate::prelude::{FxHashMap, FxHashSet};
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::{SortId, SortKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cardinality {
    Exact(usize),
    AboveCap,
    Unknown,
}

fn bounded(value: usize, cap: usize) -> Cardinality {
    if value <= cap {
        Cardinality::Exact(value)
    } else {
        Cardinality::AboveCap
    }
}

/// Only exact values at or below `cap` can justify a pigeonhole refutation.
/// Larger cardinalities and unknown cardinalities never become small numbers.
/// The explicit stack also handles deeply nested array sorts.
fn sort_cardinality(manager: &TermManager, root: SortId, cap: usize) -> Cardinality {
    enum Frame {
        Visit(SortId),
        Array(SortId, SortId, SortId),
    }
    let mut stack = vec![Frame::Visit(root)];
    let mut values = FxHashMap::default();
    let mut in_progress = FxHashSet::default();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(sort) => {
                if values.contains_key(&sort) {
                    continue;
                }
                if !in_progress.insert(sort) {
                    return Cardinality::Unknown;
                }
                let Some(data) = manager.sorts.get(sort) else {
                    return Cardinality::Unknown;
                };
                let value = match data.kind {
                    SortKind::Bool => bounded(2, cap),
                    SortKind::BitVec(0) => Cardinality::Unknown,
                    SortKind::BitVec(width) => match 1usize.checked_shl(width) {
                        Some(size) => bounded(size, cap),
                        None => Cardinality::AboveCap,
                    },
                    SortKind::RoundingMode => bounded(5, cap),
                    SortKind::Array { domain, range } => {
                        stack.push(Frame::Array(sort, domain, range));
                        stack.push(Frame::Visit(range));
                        stack.push(Frame::Visit(domain));
                        continue;
                    }
                    SortKind::Int
                    | SortKind::Real
                    | SortKind::String
                    | SortKind::FloatingPoint { .. }
                    | SortKind::Uninterpreted(_)
                    | SortKind::Parameter(_)
                    | SortKind::Parametric { .. }
                    | SortKind::Datatype(_)
                    | SortKind::Set(_)
                    | SortKind::Bag(_)
                    | SortKind::FiniteField(_)
                    | SortKind::Seq(_) => Cardinality::Unknown,
                };
                in_progress.remove(&sort);
                values.insert(sort, value);
            }
            Frame::Array(sort, domain, range) => {
                let domain = values.get(&domain).copied().unwrap_or(Cardinality::Unknown);
                let range = values.get(&range).copied().unwrap_or(Cardinality::Unknown);
                let value = match (domain, range) {
                    (Cardinality::Unknown, _) | (_, Cardinality::Unknown) => Cardinality::Unknown,
                    (_, Cardinality::Exact(1)) => bounded(1, cap),
                    // Every SMT sort is nonempty. Increasing either a positive
                    // exponent or a base >= 2 cannot decrease the cardinality.
                    (_, Cardinality::AboveCap) => Cardinality::AboveCap,
                    (Cardinality::AboveCap, Cardinality::Exact(base)) if base >= 2 => {
                        Cardinality::AboveCap
                    }
                    (Cardinality::Exact(exponent), Cardinality::Exact(base)) => {
                        bounded_power(base, exponent, cap)
                    }
                    _ => Cardinality::Unknown,
                };
                in_progress.remove(&sort);
                values.insert(sort, value);
            }
        }
    }
    values.get(&root).copied().unwrap_or(Cardinality::Unknown)
}

fn bounded_power(mut base: usize, mut exponent: usize, cap: usize) -> Cardinality {
    let mut result = 1usize;
    while exponent != 0 {
        if exponent & 1 != 0 {
            let Some(next) = result.checked_mul(base).filter(|&value| value <= cap) else {
                return Cardinality::AboveCap;
            };
            result = next;
        }
        exponent >>= 1;
        if exponent != 0 {
            let Some(next) = base.checked_mul(base).filter(|&value| value <= cap) else {
                return Cardinality::AboveCap;
            };
            base = next;
        }
    }
    bounded(result, cap)
}

/// An n-ary distinct atom is false when n exceeds the exact array cardinality.
/// The conclusion is universally valid, including conditional/negative atoms.
pub(super) fn build_cardinality_refutations(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
) {
    for &atom in &collected.distinct_atoms {
        let Some(TermKind::Distinct(args)) = manager.get(atom).map(|node| &node.kind) else {
            continue;
        };
        if args.len() < 2 {
            continue;
        }
        let Some(sort) = args
            .first()
            .and_then(|arg| manager.get(*arg))
            .map(|node| node.sort)
        else {
            continue;
        };
        if !manager
            .sorts
            .get(sort)
            .is_some_and(|s| matches!(s.kind, SortKind::Array { .. }))
            || args
                .iter()
                .any(|arg| manager.get(*arg).is_none_or(|node| node.sort != sort))
        {
            continue;
        }
        if matches!(
            sort_cardinality(manager, sort, args.len() - 1),
            Cardinality::Exact(_)
        ) {
            candidates.push(manager.mk_not(atom));
        }
    }
}

/// Complete value lists for Bool and bit-vector domains of at most eight values.
/// Other sorts continue to use the existing extensionality-witness path.
pub(super) fn enumerable_index_values(
    manager: &mut TermManager,
    sort: SortId,
) -> Option<Vec<TermId>> {
    match manager.sorts.get(sort)?.kind {
        SortKind::Bool => Some(vec![manager.mk_false(), manager.mk_true()]),
        SortKind::BitVec(width @ 1..=3) => Some(
            (0..1u32 << width)
                .map(|v| manager.mk_bitvec(v, width))
                .collect(),
        ),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
