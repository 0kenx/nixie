//! Select-Store Elimination Tactic for Array Theory.
//!
//! Simplifies array expressions by eliminating redundant select-store patterns:
//! - select(store(a, i, v), i) → v
//! - select(store(a, i, v), j) → select(a, j) when i ≠ j
//! - store(store(a, i, v1), i, v2) → store(a, i, v2)
//! - Array extensionality reasoning

use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::Rc;
use crate::prelude::*;

/// Select-store elimination tactic.
pub struct SelectStoreElimTactic {
    /// Rewrite cache
    cache: FxHashMap<TermId, TermId>,
    /// Store terms reachable from a formula handed to [`SelectStoreElimTactic::apply`].
    ///
    /// Membership – not the chain itself – is what decides whether
    /// extensionality may fire, so the scan phase only has to record the set.
    store_terms: FxHashSet<TermId>,
    /// Store chains, materialized on demand and shared by [`Rc`].
    ///
    /// Only the terms extensionality actually asks about ever get a chain, so
    /// a long store spine costs one entry instead of one per spine node.
    chain_cache: FxHashMap<TermId, Rc<StoreChain>>,
    /// Statistics
    stats: SelectStoreElimStats,
}

/// A chain of store operations on the same base array.
#[derive(Debug, Clone)]
pub struct StoreChain {
    /// Base array (innermost array)
    pub base: TermId,
    /// Sequence of store operations: (index, value)
    pub stores: Vec<(TermId, TermId)>,
}

/// Select-store elimination statistics.
#[derive(Debug, Clone, Default)]
pub struct SelectStoreElimStats {
    /// select(store(a,i,v), i) → v eliminations
    pub select_store_same_index: usize,
    /// select(store(a,i,v), j) → select(a,j) with i≠j
    pub select_store_diff_index: usize,
    /// store(store(a,i,v1), i, v2) → store(a,i,v2)
    pub redundant_store_elim: usize,
    /// Terms rewritten
    pub terms_rewritten: usize,
    /// Extensionality applications
    pub extensionality_apps: usize,
}

impl SelectStoreElimTactic {
    /// Create a new select-store elimination tactic.
    pub fn new() -> Self {
        Self {
            cache: FxHashMap::default(),
            store_terms: FxHashSet::default(),
            chain_cache: FxHashMap::default(),
            stats: SelectStoreElimStats::default(),
        }
    }

    /// Apply the tactic to a formula.
    pub fn apply(&mut self, formula: TermId, tm: &mut TermManager) -> Result<TermId, String> {
        // Phase 1: Record which terms are store spines
        self.collect_store_terms(formula, tm)?;

        // Phase 2: Rewrite formula
        let rewritten = self.rewrite(formula, tm)?;

        Ok(rewritten)
    }

    /// Record every store term reachable from `tid`.
    ///
    /// Iterative (explicit heap stack plus a `visited` set): the term DAG's
    /// depth follows the input formula – a chain of `store`s is exactly the
    /// shape this tactic exists for – so a recursive walk could overflow the
    /// native stack on a deep formula, and would re-walk shared sub-DAGs once
    /// per incoming edge.
    ///
    /// This phase deliberately does *not* materialize chains. Recording a
    /// [`StoreChain`] per store node re-walked the whole spine from each of its
    /// nodes, which is quadratic in time and memory in the chain length; the
    /// sole consumer ([`Self::apply_extensionality`]) asks about a handful of
    /// terms, so chains are built on demand by [`Self::store_chain`]. Terms are
    /// immutable once interned, so an on-demand chain is identical to the one
    /// this phase used to precompute.
    fn collect_store_terms(&mut self, tid: TermId, tm: &TermManager) -> Result<(), String> {
        let mut stack = vec![tid];
        let mut visited: FxHashSet<TermId> = FxHashSet::default();

        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }

            let term = tm.get(current).ok_or("term not found")?;
            let kind = &term.kind;

            // Only stores are recorded; every other kind contributes nothing
            // but its children, which `get_children` supplies below.
            if let TermKind::Store(_, _, _) = kind {
                self.store_terms.insert(current);
            }

            stack.extend(self.get_children(kind));
        }

        Ok(())
    }

    /// The store chain of `tid`, if `tid` is a store term seen by
    /// [`Self::collect_store_terms`].
    ///
    /// Chains are memoized and handed out behind an [`Rc`], so repeated
    /// extensionality checks over the same array share one materialization.
    fn store_chain(
        &mut self,
        tid: TermId,
        tm: &TermManager,
    ) -> Result<Option<Rc<StoreChain>>, String> {
        if !self.store_terms.contains(&tid) {
            return Ok(None);
        }

        if let Some(chain) = self.chain_cache.get(&tid) {
            return Ok(Some(Rc::clone(chain)));
        }

        let chain = Rc::new(Self::analyze_store_chain(tid, tm)?);
        self.chain_cache.insert(tid, Rc::clone(&chain));
        Ok(Some(chain))
    }

    /// Analyze a store chain starting from a store term.
    fn analyze_store_chain(store_tid: TermId, tm: &TermManager) -> Result<StoreChain, String> {
        let mut stores = Vec::new();
        let mut current = store_tid;

        loop {
            let term = tm.get(current).ok_or("term not found")?;

            match &term.kind {
                TermKind::Store(array, index, value) => {
                    stores.push((*index, *value));
                    current = *array;
                }
                _ => {
                    // Reached base array
                    return Ok(StoreChain {
                        base: current,
                        stores,
                    });
                }
            }
        }
    }

    /// Rewrite a term applying select-store simplifications.
    ///
    /// Iterative (explicit heap stack): the walk is bottom-up – a node is
    /// rewritten only once its children have been, exactly as the recursive
    /// version did – but the pending work lives on the heap, so a deeply
    /// nested formula can no longer exhaust the native stack. The rewrite
    /// cache is consulted on entry and filled on completion, as before.
    fn rewrite(&mut self, tid: TermId, tm: &mut TermManager) -> Result<TermId, String> {
        /// Work item for the iterative rewriter.
        enum RewriteTask {
            /// Rewrite this term (its children first).
            Enter(TermId),
            /// Rebuild a `select` from the top two results.
            BuildSelect(TermId),
            /// Rebuild a `store` from the top three results.
            BuildStore(TermId),
            /// Rebuild an equality (extensionality) from the top two results.
            BuildEq(TermId),
            /// Rebuild an `and` from the top `n` results.
            BuildAnd(TermId, usize),
            /// Rebuild an `or` from the top `n` results.
            BuildOr(TermId, usize),
            /// Rebuild a `not` from the single result on top.
            BuildNot(TermId),
        }

        let mut tasks = vec![RewriteTask::Enter(tid)];
        let mut results: Vec<TermId> = Vec::new();

        while let Some(task) = tasks.pop() {
            match task {
                RewriteTask::Enter(current) => {
                    if let Some(&cached) = self.cache.get(&current) {
                        results.push(cached);
                        continue;
                    }

                    let term = tm.get(current).ok_or("term not found")?;
                    let kind = term.kind.clone();

                    match kind {
                        TermKind::Select(array, index) => {
                            tasks.push(RewriteTask::BuildSelect(current));
                            tasks.push(RewriteTask::Enter(index));
                            tasks.push(RewriteTask::Enter(array));
                        }
                        TermKind::Store(array, index, value) => {
                            tasks.push(RewriteTask::BuildStore(current));
                            tasks.push(RewriteTask::Enter(value));
                            tasks.push(RewriteTask::Enter(index));
                            tasks.push(RewriteTask::Enter(array));
                        }
                        TermKind::Eq(lhs, rhs) => {
                            tasks.push(RewriteTask::BuildEq(current));
                            tasks.push(RewriteTask::Enter(rhs));
                            tasks.push(RewriteTask::Enter(lhs));
                        }
                        TermKind::And(args) => {
                            tasks.push(RewriteTask::BuildAnd(current, args.len()));
                            tasks.extend(args.iter().rev().map(|&a| RewriteTask::Enter(a)));
                        }
                        TermKind::Or(args) => {
                            tasks.push(RewriteTask::BuildOr(current, args.len()));
                            tasks.extend(args.iter().rev().map(|&a| RewriteTask::Enter(a)));
                        }
                        TermKind::Not(arg) => {
                            tasks.push(RewriteTask::BuildNot(current));
                            tasks.push(RewriteTask::Enter(arg));
                        }
                        // Every other term kind is left as-is, matching the
                        // recursive version's `rewrite_children` fall-through.
                        _ => self.finish_rewrite(current, current, &mut results),
                    }
                }
                RewriteTask::BuildSelect(current) => {
                    let (array, index) = Self::take_two(&mut results)?;
                    let result = self.simplify_select_store(array, index, tm)?;
                    self.finish_rewrite(current, result, &mut results);
                }
                RewriteTask::BuildStore(current) => {
                    let value = Self::take_one(&mut results)?;
                    let (array, index) = Self::take_two(&mut results)?;
                    let result = self.simplify_store_store(array, index, value, tm)?;
                    self.finish_rewrite(current, result, &mut results);
                }
                RewriteTask::BuildEq(current) => {
                    let (lhs, rhs) = Self::take_two(&mut results)?;
                    let result = self.apply_extensionality(lhs, rhs, tm)?;
                    self.finish_rewrite(current, result, &mut results);
                }
                RewriteTask::BuildAnd(current, arity) => {
                    let args = Self::take_n(&mut results, arity)?;
                    let result = tm.mk_and(args);
                    self.finish_rewrite(current, result, &mut results);
                }
                RewriteTask::BuildOr(current, arity) => {
                    let args = Self::take_n(&mut results, arity)?;
                    let result = tm.mk_or(args);
                    self.finish_rewrite(current, result, &mut results);
                }
                RewriteTask::BuildNot(current) => {
                    let arg = Self::take_one(&mut results)?;
                    let result = tm.mk_not(arg);
                    self.finish_rewrite(current, result, &mut results);
                }
            }
        }

        results
            .pop()
            .ok_or_else(|| "rewrite produced no result".to_string())
    }

    /// Record a completed rewrite and make it available to the parent task.
    fn finish_rewrite(&mut self, tid: TermId, result: TermId, results: &mut Vec<TermId>) {
        // A shared DAG node can be entered twice before either completion, so
        // only the first completion counts towards the statistic.
        if self.cache.insert(tid, result).is_none() && result != tid {
            self.stats.terms_rewritten += 1;
        }
        results.push(result);
    }

    /// Detach the single most recent result.
    fn take_one(results: &mut Vec<TermId>) -> Result<TermId, String> {
        results
            .pop()
            .ok_or_else(|| "rewrite result stack underflow".to_string())
    }

    /// Detach the two most recent results, in their original order.
    fn take_two(results: &mut Vec<TermId>) -> Result<(TermId, TermId), String> {
        let second = Self::take_one(results)?;
        let first = Self::take_one(results)?;
        Ok((first, second))
    }

    /// Detach the `n` most recent results, in their original order.
    fn take_n(results: &mut Vec<TermId>, n: usize) -> Result<Vec<TermId>, String> {
        if results.len() < n {
            return Err("rewrite result stack underflow".to_string());
        }
        let start = results.len() - n;
        Ok(results.split_off(start))
    }

    /// Simplify select(store(...), index) patterns.
    fn simplify_select_store(
        &mut self,
        array: TermId,
        index: TermId,
        tm: &mut TermManager,
    ) -> Result<TermId, String> {
        let array_term = tm.get(array).ok_or("array term not found")?;

        match &array_term.kind {
            TermKind::Store(inner_array, store_index, store_value) => {
                // Check if indices are equal
                if self.indices_equal(index, *store_index, tm)? {
                    // select(store(a, i, v), i) → v
                    self.stats.select_store_same_index += 1;
                    return Ok(*store_value);
                }

                // Check if indices are definitely different
                if self.indices_disjoint(index, *store_index, tm)? {
                    // select(store(a, i, v), j) → select(a, j) when i ≠ j
                    self.stats.select_store_diff_index += 1;
                    return Ok(tm.mk_select(*inner_array, index));
                }

                // Can't simplify, reconstruct
                Ok(tm.mk_select(array, index))
            }
            _ => {
                // No simplification
                Ok(tm.mk_select(array, index))
            }
        }
    }

    /// Simplify store(store(...), index, value) patterns.
    fn simplify_store_store(
        &mut self,
        array: TermId,
        index: TermId,
        value: TermId,
        tm: &mut TermManager,
    ) -> Result<TermId, String> {
        let array_term = tm.get(array).ok_or("array term not found")?;

        match &array_term.kind {
            TermKind::Store(inner_array, inner_index, _inner_value) => {
                // Check if indices are equal
                if self.indices_equal(index, *inner_index, tm)? {
                    // store(store(a, i, v1), i, v2) → store(a, i, v2)
                    self.stats.redundant_store_elim += 1;
                    return Ok(tm.mk_store(*inner_array, index, value));
                }

                // Can't simplify, reconstruct
                Ok(tm.mk_store(array, index, value))
            }
            _ => {
                // No simplification
                Ok(tm.mk_store(array, index, value))
            }
        }
    }

    /// Apply array extensionality: (∀i. select(a,i) = select(b,i)) ⇒ a = b.
    ///
    /// Both sides are the *already rewritten* operands: the iterative
    /// [`Self::rewrite`] schedules them as child tasks, so rewriting them again
    /// here would repeat the whole sub-walk.
    fn apply_extensionality(
        &mut self,
        lhs_rewritten: TermId,
        rhs_rewritten: TermId,
        tm: &mut TermManager,
    ) -> Result<TermId, String> {
        // Check if both are arrays with known stores
        let lhs_chain = self.store_chain(lhs_rewritten, tm)?;
        let rhs_chain = self.store_chain(rhs_rewritten, tm)?;
        if let (Some(lhs_chain), Some(rhs_chain)) = (lhs_chain, rhs_chain) {
            // If they have the same base and same stores, they're equal
            if lhs_chain.base == rhs_chain.base
                && self.stores_equivalent(&lhs_chain.stores, &rhs_chain.stores, tm)?
            {
                self.stats.extensionality_apps += 1;
                return Ok(tm.mk_true());
            }
        }

        // No simplification, reconstruct
        Ok(tm.mk_eq(lhs_rewritten, rhs_rewritten))
    }

    /// Check if two store sequences are equivalent.
    fn stores_equivalent(
        &self,
        stores1: &[(TermId, TermId)],
        stores2: &[(TermId, TermId)],
        tm: &TermManager,
    ) -> Result<bool, String> {
        if stores1.len() != stores2.len() {
            return Ok(false);
        }

        // Create maps for easier comparison
        let mut map1: FxHashMap<TermId, TermId> = FxHashMap::default();
        let mut map2: FxHashMap<TermId, TermId> = FxHashMap::default();

        for (idx, val) in stores1 {
            map1.insert(*idx, *val);
        }

        for (idx, val) in stores2 {
            map2.insert(*idx, *val);
        }

        // Check if all indices map to the same values
        for (idx, val1) in &map1 {
            if let Some(val2) = map2.get(idx) {
                if !self.values_equal(*val1, *val2, tm)? {
                    return Ok(false);
                }
            } else {
                return Ok(false);
            }
        }

        Ok(true)
    }

    /// Check if two indices are equal.
    fn indices_equal(&self, idx1: TermId, idx2: TermId, tm: &TermManager) -> Result<bool, String> {
        if idx1 == idx2 {
            return Ok(true);
        }

        // Syntactic equality
        let term1 = tm.get(idx1).ok_or("term not found")?;
        let term2 = tm.get(idx2).ok_or("term not found")?;

        // Check if both are constants with the same value
        match (&term1.kind, &term2.kind) {
            (TermKind::IntConst(v1), TermKind::IntConst(v2)) => Ok(v1 == v2),
            (
                TermKind::BitVecConst {
                    value: v1,
                    width: w1,
                },
                TermKind::BitVecConst {
                    value: v2,
                    width: w2,
                },
            ) => Ok(v1 == v2 && w1 == w2),
            _ => Ok(false),
        }
    }

    /// Check if two indices are definitely disjoint.
    fn indices_disjoint(
        &self,
        idx1: TermId,
        idx2: TermId,
        tm: &TermManager,
    ) -> Result<bool, String> {
        if idx1 == idx2 {
            return Ok(false);
        }

        let term1 = tm.get(idx1).ok_or("term not found")?;
        let term2 = tm.get(idx2).ok_or("term not found")?;

        // Check if both are different constants
        match (&term1.kind, &term2.kind) {
            (TermKind::IntConst(v1), TermKind::IntConst(v2)) => Ok(v1 != v2),
            (
                TermKind::BitVecConst {
                    value: v1,
                    width: w1,
                },
                TermKind::BitVecConst {
                    value: v2,
                    width: w2,
                },
            ) => {
                if w1 != w2 {
                    return Ok(false);
                }
                Ok(v1 != v2)
            }
            _ => Ok(false),
        }
    }

    /// Check if two values are equal.
    fn values_equal(&self, val1: TermId, val2: TermId, tm: &TermManager) -> Result<bool, String> {
        self.indices_equal(val1, val2, tm)
    }

    /// Get children of a term kind.
    fn get_children(&self, kind: &TermKind) -> Vec<TermId> {
        match kind {
            TermKind::And(args) | TermKind::Or(args) => args.to_vec(),
            TermKind::Not(arg) => vec![*arg],
            TermKind::Eq(l, r) | TermKind::Le(l, r) | TermKind::Lt(l, r) => vec![*l, *r],
            TermKind::Select(a, i) => vec![*a, *i],
            TermKind::Store(a, i, v) => vec![*a, *i, *v],
            _ => vec![],
        }
    }

    /// Get statistics.
    pub fn stats(&self) -> &SelectStoreElimStats {
        &self.stats
    }
}

impl Default for SelectStoreElimTactic {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
