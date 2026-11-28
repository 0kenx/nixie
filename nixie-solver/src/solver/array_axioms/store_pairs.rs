//! The store-congruence family of lazy array axioms, and the pair enumeration
//! that feeds it.
//!
//! One instance of the store congruence axiom per pair of distinct `store`
//! applications: `(= b1 b2) ∧ (= i1 i2) ∧ (= v1 v2) → (= S1 S2)`.  Only a pair
//! the formula already relates can matter (the emission filter in
//! [`build_store_congruence`]), and those are a small, structurally
//! identifiable subset of the `C(n, 2)` pairs of n stores: on the input terms
//! of the depth-50 `storecomm` benchmark, 2 of 4,950.
//!
//! The pairs used to be found by visiting every pair and testing it – with a
//! clone of both stores' terms per pair, and again per pair that passed.  They
//! are indexed now: the stores are grouped by their base array, the explicit
//! store equalities are attached to the store at the lower term id, and each
//! store's two lists are walked in term-id order.  The pairs thereby arrive in
//! exactly the order the all-pairs filter produced them, so the lemma sequence
//! and the point at which [`MAX_STORE_PAIRS`] cuts it are unchanged (the tests
//! hold the two enumerations to each other), at a cost of n + eligible pairs
//! per refinement round instead of n².
//!
//! `NIXIE_ARRAY_PAIR_LOG` prints that census once per refinement round:
//! stores seen, all pairs, pairs the walk visited, pairs instantiated, and
//! whether the cap cut the sequence.

use core::cmp::Ordering;

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};

use super::ArrayStructure;

/// Safety cap on the store-congruence pairs one refinement round
/// instantiates.  It counts pairs that pass the emission filter; see that
/// filter for why the unrestricted family is not wanted.
const MAX_STORE_PAIRS: usize = 512;

/// Build one store congruence instance per pair of distinct `store`
/// applications the formula already relates.
///
/// Emission filter (measured 2026-08-29: the unrestricted O(n^2) family
/// cost the differential canary 12 net solves – deep `storecomm`/`pp_sf`
/// chains carry dozens of stores and saturated the refinement loop with
/// hundreds of pairwise implications).  A pair can matter only when the
/// formula already relates the two stores: either their bases are the
/// SAME term (the permutation shape), or the pair's own equality atom is
/// present as an input equality (the goal compares the chains directly).
/// Both are O(n) in practice and cover the store-commutativity shapes
/// exactly; cross-level pairs with distinct bases and no equality atom
/// never close a refutation the other families do not already carry.
///
/// Pairs are visited in `(lower term id, higher term id)` order over the
/// stores sorted by term id, a pair related both ways once.  That is the
/// order the all-pairs loop visited them in, which is what keeps the emitted
/// sequence – and where the cap falls – identical to it.
pub(super) fn build_store_congruence(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
    numeric_premise_pairs: &mut Vec<(TermId, TermId)>,
) {
    let mut apps = collected.store_apps.clone();
    apps.sort_unstable_by_key(|t| t.raw());
    apps.dedup();
    let all_pairs = apps.len().saturating_sub(1) * apps.len() / 2;

    // The two relations, as indices: every store's position, the stores over
    // each base in term-id order (each store's rank within its group), and
    // per store the later stores an equality atom relates it to.  The
    // position map also keeps non-store operands of an equality – an array
    // variable aliased to a store – out of the pair list.
    let mut position_of: FxHashMap<TermId, usize> = FxHashMap::default();
    let mut bases: Vec<Option<TermId>> = Vec::with_capacity(apps.len());
    let mut by_base: FxHashMap<TermId, Vec<usize>> = FxHashMap::default();
    for (position, &store) in apps.iter().enumerate() {
        position_of.insert(store, position);
        if let Some(TermKind::Store(base, _, _)) = manager.get(store).map(|node| &node.kind) {
            by_base.entry(*base).or_default().push(position);
            bases.push(Some(*base));
        } else {
            bases.push(None);
        }
    }
    let rank_in_base: Vec<usize> = {
        let mut ranks = vec![usize::MAX; apps.len()];
        for group in by_base.values() {
            for (rank, &position) in group.iter().enumerate() {
                ranks[position] = rank;
            }
        }
        ranks
    };
    let mut by_equality: Vec<Vec<usize>> = vec![Vec::new(); apps.len()];
    for &(a, b) in &collected.eq_pairs {
        let (Some(&lower), Some(&higher)) = (position_of.get(&a), position_of.get(&b)) else {
            continue;
        };
        let (lower, higher) = if lower < higher {
            (lower, higher)
        } else {
            (higher, lower)
        };
        if lower != higher {
            by_equality[lower].push(higher);
        }
    }
    for partners in &mut by_equality {
        partners.sort_unstable();
        partners.dedup();
    }

    let none: [usize; 0] = [];
    let mut pairs = 0usize;
    let mut visited = 0usize;
    let mut capped = false;
    'stores: for (lower, &store) in apps.iter().enumerate() {
        let same_base = bases[lower]
            .and_then(|base| by_base.get(&base))
            .map_or(&none[..], |group| &group[rank_in_base[lower] + 1..]);
        let related = &by_equality[lower];
        let (mut i, mut j) = (0, 0);
        while i < same_base.len() || j < related.len() {
            // The next related store in term-id order; one that stands in
            // both lists (same base AND an explicit equality) is visited once.
            let higher = match (same_base.get(i), related.get(j)) {
                (Some(&a), Some(&b)) => match a.cmp(&b) {
                    Ordering::Less => {
                        i += 1;
                        a
                    }
                    Ordering::Greater => {
                        j += 1;
                        b
                    }
                    Ordering::Equal => {
                        i += 1;
                        j += 1;
                        a
                    }
                },
                (Some(&a), None) => {
                    i += 1;
                    a
                }
                (None, Some(&b)) => {
                    j += 1;
                    b
                }
                (None, None) => break,
            };
            if pairs >= MAX_STORE_PAIRS {
                capped = true;
                break 'stores;
            }
            visited += 1;
            pairs += 1;
            instance(
                manager,
                store,
                apps[higher],
                candidates,
                numeric_premise_pairs,
            );
        }
    }

    tracing::debug!(
        "ARRAY-STORE-PAIRS: stores={} all_pairs={} visited={} instantiated={} capped={capped}",
        apps.len(),
        all_pairs,
        visited,
        pairs,
    );
}

/// `(= b1 b2) ∧ (= i1 i2) ∧ (= v1 v2) → (= S1 S2)` for two stores, appended
/// to `candidates`; a pair whose premises are all trivial adds nothing.
///
/// Numeric premise pairs are reported so the caller emits their trichotomy:
/// when the core commits such a premise FALSE, the arithmetic solver owes a
/// strict split it never learns otherwise, and the model collides the two
/// sides (the store-commutativity candidates kept `x = y` for exactly this
/// reason).
fn instance(
    manager: &mut TermManager,
    s1: TermId,
    s2: TermId,
    candidates: &mut Vec<TermId>,
    numeric_premise_pairs: &mut Vec<(TermId, TermId)>,
) {
    let (Some(TermKind::Store(b1, i1, v1)), Some(TermKind::Store(b2, i2, v2))) = (
        manager.get(s1).map(|node| &node.kind),
        manager.get(s2).map(|node| &node.kind),
    ) else {
        return;
    };
    let mut eqs: Vec<TermId> = Vec::new();
    for (l, r) in [(*b1, *b2), (*i1, *i2), (*v1, *v2)] {
        let numeric_pair = |t: &TermId| {
            manager.get(*t).is_some_and(|n| {
                n.sort == manager.sorts.int_sort || n.sort == manager.sorts.real_sort
            })
        };
        if numeric_pair(&l) && numeric_pair(&r) && l != r {
            let key = if l < r { (l, r) } else { (r, l) };
            if !numeric_premise_pairs.contains(&key) {
                numeric_premise_pairs.push(key);
            }
        }
        let e = manager.mk_eq(l, r);
        let trivial = manager
            .get(e)
            .is_some_and(|n| matches!(n.kind, TermKind::True));
        if !trivial {
            eqs.push(e);
        }
    }
    if eqs.is_empty() {
        return;
    }
    let antecedent = manager.mk_and(eqs);
    let conclusion = manager.mk_eq(s1, s2);
    candidates.push(manager.mk_implies(antecedent, conclusion));
}

#[cfg(test)]
mod tests;
