//! A selector or a tester applied to a datatype **constructor application**,
//! decided at construction (`#P2b-82`, re-fix pass 16).
//!
//! Datatypes are free (SMT-LIB 2.6 §4.2.3): `(hd (cons a b))` is `a` and
//! `((_ is cons) (cons a b))` is `true` in every model, `((_ is nil) (cons a
//! b))` is `false`.  Only a selector of the constructor that built the value
//! is determined; `(hd nil)` is left alone – SMT-LIB leaves it unspecified.
//!
//! Folding in the builder reaches selectors nested inside other applications.
//! Substitution uses the same entry points; `fold_constructor_accessors` also
//! normalizes existing terms in a bottom-up heap traversal.
//!
//! Declaration keys belong to the sort manager; AST keys belong to the term
//! manager. Compare their resolved names, never numeric keys from different
//! interners. `TermManager::declare_datatype` normalizes term-key declarations
//! at the API boundary; `SortManager::declare_datatype` takes sort-local keys.

use super::super::term::{TermId, TermKind};
use super::super::traversal::get_children;
use super::TermManager;
use crate::interner::Spur;
use crate::prelude::*;
use crate::sort::SortId;

impl TermManager {
    /// `(selector arg)` of sort `result_sort`, folded to the field when `arg`
    /// is an application of the constructor `selector` belongs to.
    pub(crate) fn mk_dt_selector_spur(
        &mut self,
        selector: Spur,
        arg: TermId,
        result_sort: SortId,
    ) -> TermId {
        if let Some(lifted) = self.lift_over_dt_ite(arg, &mut |manager, branch| {
            manager.mk_dt_selector_leaf(selector, branch, result_sort)
        }) {
            return lifted;
        }
        self.mk_dt_selector_leaf(selector, arg, result_sort)
    }

    fn mk_dt_selector_leaf(&mut self, selector: Spur, arg: TermId, result_sort: SortId) -> TermId {
        if let Some(field) = self.selector_over_constructor(selector, arg, result_sort) {
            return field;
        }
        self.intern(TermKind::DtSelector { selector, arg }, result_sort)
    }

    /// `((_ is constructor) arg)`, folded to `true` / `false` when `arg` is an
    /// application of a constructor of the same datatype.
    pub(crate) fn mk_dt_tester_spur(&mut self, constructor: Spur, arg: TermId) -> TermId {
        if let Some(lifted) = self.lift_over_dt_ite(arg, &mut |manager, branch| {
            manager.mk_dt_tester_leaf(constructor, branch)
        }) {
            return lifted;
        }
        self.mk_dt_tester_leaf(constructor, arg)
    }

    fn mk_dt_tester_leaf(&mut self, constructor: Spur, arg: TermId) -> TermId {
        if let Some(holds) = self.tester_over_constructor(constructor, arg) {
            return self.mk_bool(holds);
        }
        self.intern(
            TermKind::DtTester { constructor, arg },
            self.sorts.bool_sort,
        )
    }

    /// Fold constructor selectors/testers throughout a term in one bottom-up
    /// traversal. Nested accessor chains have no native-stack or round limit.
    pub fn fold_constructor_accessors(&mut self, term: TermId) -> TermId {
        let mut stack = vec![(term, false)];
        let mut folded: FxHashMap<TermId, TermId> = FxHashMap::default();
        while let Some((current, expanded)) = stack.pop() {
            if folded.contains_key(&current) {
                continue;
            }
            let Some(node) = self.get(current).cloned() else {
                panic!("invalid term in constructor accessor rewrite: {current:?}");
            };
            if !expanded {
                stack.push((current, true));
                stack.extend(
                    get_children(&node.kind)
                        .into_iter()
                        .rev()
                        .map(|child| (child, false)),
                );
                continue;
            }
            let sub = |child| match folded.get(&child) {
                Some(&result) => result,
                None => panic!("missing constructor accessor rewrite child: {child:?}"),
            };
            // The rewrite is a context-independent identity, not a variable
            // substitution: binder names and lexical scopes stay unchanged.
            // Patterns are annotations, retained verbatim (as get_children does).
            let result = match node.kind {
                TermKind::Forall {
                    vars,
                    body,
                    patterns,
                } => self.intern(
                    TermKind::Forall {
                        vars,
                        body: sub(body),
                        patterns,
                    },
                    node.sort,
                ),
                TermKind::Exists {
                    vars,
                    body,
                    patterns,
                } => self.intern(
                    TermKind::Exists {
                        vars,
                        body: sub(body),
                        patterns,
                    },
                    node.sort,
                ),
                TermKind::Let { bindings, body } => self.intern(
                    TermKind::Let {
                        bindings: bindings
                            .into_iter()
                            .map(|(name, value)| (name, sub(value)))
                            .collect(),
                        body: sub(body),
                    },
                    node.sort,
                ),
                TermKind::Match {
                    scrutinee,
                    mut cases,
                } => {
                    for case in &mut cases {
                        case.body = sub(case.body);
                    }
                    self.intern(
                        TermKind::Match {
                            scrutinee: sub(scrutinee),
                            cases,
                        },
                        node.sort,
                    )
                }
                kind => self.rebuild_children_with(kind, node.sort, sub),
            };
            folded.insert(current, result);
        }
        match folded.get(&term) {
            Some(&result) => result,
            None => panic!("missing constructor accessor rewrite root"),
        }
    }

    /// The field `selector` reads from the constructor application `arg`, or
    /// `None` when `arg` is not one, `selector` is not a selector of its
    /// constructor, or the field's sort is not `result_sort`.
    fn selector_over_constructor(
        &self,
        selector: Spur,
        arg: TermId,
        result_sort: SortId,
    ) -> Option<TermId> {
        let node = self.get(arg)?;
        let TermKind::DtConstructor { constructor, args } = &node.kind else {
            return None;
        };
        let name = self.sorts.datatype_name(node.sort)?;
        let def = self.sorts.get_datatype(name)?;
        let declared = def
            .constructors
            .get(self.constructor_index(node.sort, *constructor)?)?;
        if declared.selectors.len() != args.len() {
            return None;
        }
        let position = declared
            .selectors
            .iter()
            .position(|&(field, _)| self.sorts.resolve_spur(field) == self.resolve_str(selector))?;
        let field = *args.get(position)?;
        (self.get(field)?.sort == result_sort).then_some(field)
    }

    /// Whether the constructor application `arg` was built by `constructor`,
    /// or `None` when `arg` is not a constructor application or `constructor`
    /// is not a constructor of its datatype.
    fn tester_over_constructor(&self, constructor: Spur, arg: TermId) -> Option<bool> {
        let node = self.get(arg)?;
        let TermKind::DtConstructor {
            constructor: built, ..
        } = &node.kind
        else {
            return None;
        };
        let name = self.sorts.datatype_name(node.sort)?;
        self.sorts.get_datatype(name)?;
        self.constructor_index(node.sort, constructor)?;
        Some(*built == constructor)
    }

    /// The position of `constructor` among the constructors of the datatype
    /// of `sort`, or `None` when it is not one of them: by interned key,
    /// through the memo [`TermManager::dt_constructor_keys`] – the first
    /// constructor whose name is `constructor`'s string, as the resolved
    /// string comparison found it.
    fn constructor_index(&self, sort: SortId, constructor: crate::interner::Spur) -> Option<usize> {
        let def = self.sorts.get_datatype(self.sorts.datatype_name(sort)?)?;
        let mut memo = self.dt_constructor_keys.borrow_mut();
        let generation = self.sorts.datatype_generation();
        if memo.0 != generation {
            memo.0 = generation;
            memo.1.clear();
        }
        let keys = memo.1.entry(sort).or_insert_with(|| {
            def.constructors
                .iter()
                .map(|c| self.interner.get(self.sorts.resolve_spur(c.name)))
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
        keys.iter().position(|key| *key == Some(constructor))
    }
}

#[cfg(test)]
mod tests;
