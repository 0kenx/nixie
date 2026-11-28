//! Faithful re-interning of a CHC system into a fresh, independent
//! [`TermManager`].
//!
//! Spacer borrows `&mut TermManager` for the whole of a solve, and term
//! interning is not thread-safe, so genuinely parallel solving requires each
//! worker thread to own a *private* term arena. A [`ChcSystem`] is not `Clone`
//! (it holds atomic id counters) and its rule terms live in one specific
//! arena, so to hand a worker an independent copy we must rebuild every rule
//! term in a brand-new arena – which is exactly what this module does.
//!
//! The translation is **fail-closed**: it only handles the linear
//! arithmetic / boolean fragment that the Spacer engine solves soundly
//! (`is_supported_fragment` in `pdr.rs`). Any term or sort outside that
//! fragment (bit-vectors, arrays, strings, floating-point, uninterpreted
//! functions, quantifiers) makes [`translate_system`] return `None`, so the
//! caller can fall back to the sound single-arena sequential engine rather
//! than risk an unfaithful copy.
//!
//! Predicates and rules are rebuilt in their original insertion order, so the
//! translated [`ChcSystem`] reproduces the exact same [`crate::chc::PredId`]/
//! [`crate::chc::RuleId`] numbering – the copy is structurally identical to
//! the original and yields the same verdict.
//!
//! Reference: Z3's `ast_translation` (`src/ast/ast_translation.cpp`).

use crate::chc::{ChcSystem, PredicateApp, RuleBody, RuleHead};
use nixie_core::ast::TermKind;
use nixie_core::{SortId, SortKind, TermId, TermManager};
use rustc_hash::FxHashMap;

/// Rebuild `(src_terms, src_system)` as an independent `(TermManager,
/// ChcSystem)` pair whose terms live in a fresh arena.
///
/// Returns `None` if any predicate sort, rule variable sort, or rule term
/// falls outside the translatable linear-arithmetic/boolean fragment, or if
/// the rebuilt system fails to reproduce the original id numbering (a
/// defensive invariant check). On `None` the caller must not assume any
/// parallel copy is available.
#[must_use]
pub fn translate_system(
    src_terms: &TermManager,
    src_system: &ChcSystem,
) -> Option<(TermManager, ChcSystem)> {
    let mut dest_terms = TermManager::new();
    let mut dest_system = ChcSystem::new();
    let mut tr = Translator {
        src: src_terms,
        memo: FxHashMap::default(),
    };

    // Rebuild predicate declarations in insertion order so ids line up.
    for pred in src_system.predicates() {
        let mut params: Vec<SortId> = Vec::with_capacity(pred.params.len());
        for &sort in &pred.params {
            params.push(tr.sort(&mut dest_terms, sort)?);
        }
        let id = dest_system.declare_predicate(pred.name.clone(), params);
        if id != pred.id {
            return None;
        }
    }

    // Rebuild rules in insertion order so ids line up.
    for rule in src_system.rules() {
        let mut vars: Vec<(String, SortId)> = Vec::with_capacity(rule.vars.len());
        for (name, sort) in &rule.vars {
            vars.push((name.clone(), tr.sort(&mut dest_terms, *sort)?));
        }

        let mut body_preds: Vec<PredicateApp> = Vec::with_capacity(rule.body.predicates.len());
        for app in &rule.body.predicates {
            let mut args: Vec<TermId> = Vec::with_capacity(app.args.len());
            for &arg in &app.args {
                args.push(tr.term(&mut dest_terms, arg)?);
            }
            body_preds.push(PredicateApp::new(app.pred, args));
        }
        let constraint = tr.term(&mut dest_terms, rule.body.constraint)?;
        let body = RuleBody::new(body_preds, constraint);

        let head = match &rule.head {
            RuleHead::Query => RuleHead::Query,
            RuleHead::Predicate(app) => {
                let mut args: Vec<TermId> = Vec::with_capacity(app.args.len());
                for &arg in &app.args {
                    args.push(tr.term(&mut dest_terms, arg)?);
                }
                RuleHead::Predicate(PredicateApp::new(app.pred, args))
            }
        };

        let rid = dest_system.add_rule(vars, body, head, rule.name.clone());
        if rid != rule.id {
            return None;
        }
    }

    Some((dest_terms, dest_system))
}

/// Stateful helper that memoizes translated terms so shared subterms are
/// rebuilt once (preserving structural sharing and avoiding exponential
/// blow-up on DAG-shaped terms).
struct Translator<'s> {
    src: &'s TermManager,
    memo: FxHashMap<TermId, TermId>,
}

impl Translator<'_> {
    /// Translate a sort id from the source arena into the destination arena.
    ///
    /// Only the base sorts the Spacer engine reasons about are supported;
    /// everything else fails closed with `None`.
    fn sort(&self, dest: &mut TermManager, sort: SortId) -> Option<SortId> {
        match self.src.sorts.get(sort)?.kind {
            SortKind::Bool => Some(dest.sorts.bool_sort),
            SortKind::Int => Some(dest.sorts.int_sort),
            SortKind::Real => Some(dest.sorts.real_sort),
            _ => None,
        }
    }

    /// Translate a term id from the source arena into the destination arena,
    /// returning `None` for any kind outside the supported fragment.
    ///
    /// Walked with an explicit heap stack. The previous form recursed once
    /// per nesting level (mutually with `terms`); the memo made it linear in
    /// DAG size but did nothing about depth, and the return type is
    /// `Option<TermId>` whose `None` already means "outside the supported
    /// fragment" – so a depth cap could not be distinguished from that and
    /// would silently drop a translatable rule instead of translating it.
    fn term(&mut self, dest: &mut TermManager, root: TermId) -> Option<TermId> {
        let mut stack: Vec<(TermId, bool)> = vec![(root, false)];

        while let Some((current, expanded)) = stack.pop() {
            if self.memo.contains_key(&current) {
                continue;
            }

            let kind = self.src.get(current)?.kind.clone();
            // `None` here means the kind is outside the fragment; the whole
            // translation fails closed, exactly as before.
            let children = Self::translatable_children(&kind)?;

            if expanded {
                let mut mapped = Vec::with_capacity(children.len());
                for child in &children {
                    mapped.push(self.memo.get(child).copied()?);
                }
                let out = self.rebuild(dest, current, &kind, &mapped)?;
                self.memo.insert(current, out);
            } else {
                stack.push((current, true));
                for child in children {
                    if !self.memo.contains_key(&child) {
                        stack.push((child, false));
                    }
                }
            }
        }

        self.memo.get(&root).copied()
    }

    /// The subterms of a translatable kind, or `None` when the kind is
    /// outside the fragment Spacer reasons about soundly (bit-vectors,
    /// arrays, strings, floating-point, uninterpreted functions,
    /// quantifiers).
    fn translatable_children(kind: &TermKind) -> Option<Vec<TermId>> {
        match kind {
            TermKind::True
            | TermKind::False
            | TermKind::IntConst(_)
            | TermKind::RealConst(_)
            | TermKind::Var(_) => Some(Vec::new()),
            TermKind::Not(a) | TermKind::Neg(a) => Some(vec![*a]),
            TermKind::And(args)
            | TermKind::Or(args)
            | TermKind::Distinct(args)
            | TermKind::Add(args)
            | TermKind::Mul(args) => Some(args.to_vec()),
            TermKind::Xor(a, b)
            | TermKind::Implies(a, b)
            | TermKind::Eq(a, b)
            | TermKind::Sub(a, b)
            | TermKind::Div(a, b)
            | TermKind::Mod(a, b)
            | TermKind::Lt(a, b)
            | TermKind::Le(a, b)
            | TermKind::Gt(a, b)
            | TermKind::Ge(a, b) => Some(vec![*a, *b]),
            TermKind::Ite(c, t, e) => Some(vec![*c, *t, *e]),
            _ => None,
        }
    }

    /// Rebuild one already-translated node in `dest`.
    ///
    /// `mapped` holds the destination ids of the children
    /// [`Self::translatable_children`] reported, in the same order.
    fn rebuild(
        &self,
        dest: &mut TermManager,
        source: TermId,
        kind: &TermKind,
        mapped: &[TermId],
    ) -> Option<TermId> {
        // Helpers keep the arity assumptions in one place: `translatable_children`
        // decided how many children each kind has, so a mismatch here would be
        // an internal inconsistency, reported as `None` rather than a panic.
        let unary = || mapped.first().copied();
        let binary = || Some((mapped.first().copied()?, mapped.get(1).copied()?));

        Some(match kind {
            TermKind::True => dest.mk_true(),
            TermKind::False => dest.mk_false(),
            TermKind::IntConst(v) => dest.mk_int(v.clone()),
            TermKind::RealConst(r) => dest.mk_real(*r),
            TermKind::Var(spur) => {
                let name = self.src.resolve_str(*spur).to_string();
                let sort = self.sort(dest, self.src.get(source)?.sort)?;
                dest.mk_var(&name, sort)
            }
            TermKind::Not(_) => dest.mk_not(unary()?),
            TermKind::Neg(_) => dest.mk_neg(unary()?),
            TermKind::And(_) => dest.mk_and(mapped.to_vec()),
            TermKind::Or(_) => dest.mk_or(mapped.to_vec()),
            TermKind::Distinct(_) => dest.mk_distinct(mapped.to_vec()),
            TermKind::Add(_) => dest.mk_add(mapped.to_vec()),
            TermKind::Mul(_) => dest.mk_mul(mapped.to_vec()),
            TermKind::Xor(_, _) => {
                let (a, b) = binary()?;
                dest.mk_xor(a, b)
            }
            TermKind::Implies(_, _) => {
                let (a, b) = binary()?;
                dest.mk_implies(a, b)
            }
            TermKind::Eq(_, _) => {
                let (a, b) = binary()?;
                dest.mk_eq(a, b)
            }
            TermKind::Sub(_, _) => {
                let (a, b) = binary()?;
                dest.mk_sub(a, b)
            }
            TermKind::Div(_, _) => {
                let (a, b) = binary()?;
                dest.mk_div(a, b)
            }
            TermKind::Mod(_, _) => {
                let (a, b) = binary()?;
                dest.mk_mod(a, b)
            }
            TermKind::Lt(_, _) => {
                let (a, b) = binary()?;
                dest.mk_lt(a, b)
            }
            TermKind::Le(_, _) => {
                let (a, b) = binary()?;
                dest.mk_le(a, b)
            }
            TermKind::Gt(_, _) => {
                let (a, b) = binary()?;
                dest.mk_gt(a, b)
            }
            TermKind::Ge(_, _) => {
                let (a, b) = binary()?;
                dest.mk_ge(a, b)
            }
            TermKind::Ite(_, _, _) => {
                let cond = mapped.first().copied()?;
                let then_branch = mapped.get(1).copied()?;
                let else_branch = mapped.get(2).copied()?;
                dest.mk_ite(cond, then_branch, else_branch)
            }
            // `translatable_children` already refused every other kind.
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests;
