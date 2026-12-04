//! DAG traversal utilities for terms
//!
//! This module provides efficient traversal mechanisms for term DAGs,
//! including visitors, iterators, and utility functions for collecting
//! subterms, free variables, and other structural information.

use super::{TermId, TermKind, TermManager};
use crate::prelude::*;
use smallvec::SmallVec;

/// Visitor trait for traversing term DAGs
pub trait TermVisitor {
    /// Visit a term (pre-order)
    fn visit_pre(&mut self, term_id: TermId, manager: &TermManager) -> VisitorAction {
        let _ = (term_id, manager);
        VisitorAction::Continue
    }

    /// Visit a term (post-order, after visiting children)
    fn visit_post(&mut self, term_id: TermId, manager: &TermManager) {
        let _ = (term_id, manager);
    }
}

/// Action to take after visiting a term
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisitorAction {
    /// Continue traversing children
    Continue,
    /// Skip children of this term
    SkipChildren,
    /// Stop traversal completely
    Stop,
}

/// Traverse a term DAG with a visitor
pub fn traverse<V: TermVisitor>(
    term_id: TermId,
    manager: &TermManager,
    visitor: &mut V,
) -> Result<(), TraversalError> {
    // Epoch-stamped dedup on the manager's shared marks array (see
    // `TermManager::fresh_visit_epoch`): no per-walk set allocation or
    // hashing, and concurrent/nested walks coexist (each holds a unique
    // epoch).
    let epoch = manager.fresh_visit_epoch();
    let mut stack = vec![(term_id, false)]; // (term_id, post_visit)

    while let Some((current_id, is_post)) = stack.pop() {
        if is_post {
            visitor.visit_post(current_id, manager);
            continue;
        }

        // Pre-visit
        let action = visitor.visit_pre(current_id, manager);

        match action {
            VisitorAction::Stop => return Ok(()),
            VisitorAction::SkipChildren => continue,
            VisitorAction::Continue => {}
        }

        // Avoid revisiting (DAG not tree)
        if !manager.visit_try_mark(epoch, current_id) {
            continue;
        }

        // Schedule post-visit
        stack.push((current_id, true));

        // Push children for pre-visit
        if let Some(term) = manager.get(current_id) {
            let children = get_children(&term.kind);
            for &child in children.iter().rev() {
                stack.push((child, false));
            }
        }
    }

    Ok(())
}

/// Traversal error
#[derive(Debug, Clone, thiserror::Error)]
pub enum TraversalError {
    /// Term not found
    #[error("Term not found: {0:?}")]
    TermNotFound(TermId),
}

/// Get immediate children of a term
#[must_use]
pub fn get_children(kind: &TermKind) -> SmallVec<[TermId; 4]> {
    let mut children = SmallVec::new();

    match kind {
        TermKind::Sequence(_, args) => children.extend_from_slice(args),
        // Nullary
        TermKind::True
        | TermKind::False
        | TermKind::IntConst(_)
        | TermKind::RealConst(_)
        | TermKind::BitVecConst { .. }
        | TermKind::FfConst { .. }
        | TermKind::StringLit(_)
        // The empty set's only payload is its sort, which is not a child;
        // the same holds for the universe set.
        | TermKind::SetEmpty(_)
        | TermKind::SetUniv(_)
        // The empty bag's only payload is its sort, like the empty set's.
        | TermKind::BagEmpty(_)
        | TermKind::Var(_) => {}

        // Unary
        TermKind::Not(a)
        | TermKind::Neg(a)
| TermKind::Exp(a)
        | TermKind::Log(a)
        | TermKind::Sin(a)
        | TermKind::Cos(a)
        | TermKind::Atan(a)
        | TermKind::Sqrt(a)
        | TermKind::BvNot(a)
        | TermKind::FfNeg(a)
        | TermKind::StrLen(a)
        | TermKind::StrToInt(a)
        | TermKind::IntToStr(a)
        | TermKind::StrToCode(a)
        | TermKind::SetSingleton(a)
        | TermKind::SetCard(a)
        | TermKind::SetComplement(a)
        | TermKind::SetChoose(a)
        | TermKind::SetRelTranspose(a)
        | TermKind::SetRelIden(a)
        | TermKind::BagCard(a)
        | TermKind::BagSetof(a)
        | TermKind::BagChoose(a)
        | TermKind::BagMap { bag: a, .. }
        | TermKind::BagFilter { bag: a, .. }
        | TermKind::StrFromCode(a) => {
            children.push(*a);
        }

        // `bag.fold f t b`: the initial accumulator and the domain bag
        // are children; the function is a bare symbol, like `bag.map`'s.
        TermKind::BagFold { init, bag, .. } => {
            children.push(*init);
            children.push(*bag);
        }

        TermKind::BvExtract { arg, .. } => {
            children.push(*arg);
        }

        // Binary
        TermKind::Implies(a, b)
        | TermKind::Xor(a, b)
        | TermKind::Eq(a, b)
        | TermKind::Sub(a, b)
        | TermKind::Div(a, b)
        | TermKind::Mod(a, b)
        | TermKind::Lt(a, b)
        | TermKind::Le(a, b)
        | TermKind::Gt(a, b)
        | TermKind::Ge(a, b)
        | TermKind::SetUnion(a, b)
        | TermKind::SetInter(a, b)
        | TermKind::SetMinus(a, b)
        | TermKind::SetMember(a, b)
        | TermKind::BagMake(a, b)
        | TermKind::BagUnionMax(a, b)
        | TermKind::BagUnionDisjoint(a, b)
        | TermKind::BagInterMin(a, b)
        | TermKind::BagDifferenceSubtract(a, b)
        | TermKind::BagDifferenceRemove(a, b)
        | TermKind::BagMember(a, b)
        | TermKind::BagSubbag(a, b)
        | TermKind::BagCount(a, b)
        | TermKind::SetRelJoin(a, b)        | TermKind::SetRelProduct(a, b)
        | TermKind::SetSubset(a, b)
        | TermKind::Select(a, b)
        | TermKind::StrConcat(a, b)
        | TermKind::StrAt(a, b)
        | TermKind::StrContains(a, b)
        | TermKind::StrPrefixOf(a, b)
        | TermKind::StrSuffixOf(a, b)
        | TermKind::StrInRe(a, b)
        | TermKind::StrLt(a, b)
        | TermKind::StrLe(a, b)
        | TermKind::BvConcat(a, b)
        | TermKind::BvAnd(a, b)
        | TermKind::BvOr(a, b)
        | TermKind::BvXor(a, b)
        | TermKind::BvAdd(a, b)
        | TermKind::BvSub(a, b)
        | TermKind::BvMul(a, b)
        | TermKind::BvUdiv(a, b)
        | TermKind::BvSdiv(a, b)
        | TermKind::BvUrem(a, b)
        | TermKind::BvSrem(a, b)
        | TermKind::BvShl(a, b)
        | TermKind::BvLshr(a, b)
        | TermKind::BvAshr(a, b)
        | TermKind::BvUlt(a, b)
        | TermKind::BvUle(a, b)
        | TermKind::BvSlt(a, b)
        | TermKind::BvSle(a, b) => {
            children.push(*a);
            children.push(*b);
        }

        // Ternary
        TermKind::Ite(c, t, e)
        | TermKind::Store(c, t, e)
        | TermKind::StrSubstr(c, t, e)
        | TermKind::StrIndexOf(c, t, e)
        | TermKind::StrReplace(c, t, e)
        | TermKind::StrReplaceAll(c, t, e)
        | TermKind::StrReplaceRe(c, t, e)
        | TermKind::StrReplaceReAll(c, t, e) => {
            children.push(*c);
            children.push(*t);
            children.push(*e);
        }

        // N-ary
        TermKind::And(args)
        | TermKind::Or(args)
        | TermKind::Add(args)
        | TermKind::Mul(args)
        | TermKind::Distinct(args)
        | TermKind::FfAdd(args)
        | TermKind::FfMul(args)
        | TermKind::FfBitsum(args) => {
            children.extend(args.iter().copied());
        }

        // Function application
        TermKind::Apply { args, .. } => {
            children.extend(args.iter().copied());
        }

        // Algebraic datatypes
        TermKind::DtConstructor { args, .. } => {
            children.extend(args.iter().copied());
        }
        TermKind::DtTester { arg, .. } | TermKind::DtSelector { arg, .. } => {
            children.push(*arg);
        }

        // Quantifiers
        TermKind::Forall { body, .. } | TermKind::Exists { body, .. } => {
            children.push(*body);
        }

        // Let bindings
        TermKind::Let { bindings, body } => {
            for (_, value) in bindings {
                children.push(*value);
            }
            children.push(*body);
        }

        // Floating-point literals have no children
        TermKind::FpLit { .. }
        | TermKind::FpPlusInfinity { .. }
        | TermKind::FpMinusInfinity { .. }
        | TermKind::FpPlusZero { .. }
        | TermKind::FpMinusZero { .. }
        | TermKind::FpNaN { .. } => {}

        // Unary FP operations
        TermKind::FpAbs(a)
        | TermKind::FpNeg(a)
        | TermKind::FpSqrt(_, a)
        | TermKind::FpRoundToIntegral(_, a)
        | TermKind::FpIsNormal(a)
        | TermKind::FpIsSubnormal(a)
        | TermKind::FpIsZero(a)
        | TermKind::FpIsInfinite(a)
        | TermKind::FpIsNaN(a)
        | TermKind::FpIsNegative(a)
        | TermKind::FpIsPositive(a)
        | TermKind::FpToReal(a)
        | TermKind::FpToFp { arg: a, .. }
        | TermKind::FpToSBV { arg: a, .. }
        | TermKind::FpToUBV { arg: a, .. }
        | TermKind::RealToFp { arg: a, .. }
        | TermKind::SBVToFp { arg: a, .. }
        | TermKind::UBVToFp { arg: a, .. } => {
            children.push(*a);
        }

        // Binary FP operations
        TermKind::FpAdd(_, a, b)
        | TermKind::FpSub(_, a, b)
        | TermKind::FpMul(_, a, b)
        | TermKind::FpDiv(_, a, b)
        | TermKind::FpRem(a, b)
        | TermKind::FpMin(a, b)
        | TermKind::FpMax(a, b)
        | TermKind::FpLeq(a, b)
        | TermKind::FpLt(a, b)
        | TermKind::FpGeq(a, b)
        | TermKind::FpGt(a, b)
        | TermKind::FpEq(a, b) => {
            children.push(*a);
            children.push(*b);
        }

        // Ternary FP operations
        TermKind::FpFma(_, a, b, c) => {
            children.push(*a);
            children.push(*b);
            children.push(*c);
        }

        // Match expression
        TermKind::Match { scrutinee, cases } => {
            children.push(*scrutinee);
            for case in cases {
                children.push(case.body);
            }
        }
    }

    children
}

/// The children of a term kind, in the order [`get_children`] lists them,
/// visited in place: `f` sees every child term as a `&mut` slot, and the
/// first error ends the walk. The exhaustive mirror of `get_children` – a new
/// [`TermKind`] variant is a compile error in both – for the passes that
/// remap a node's children without allocating (an import, a rename).
impl TermKind {
    /// See the type-level docs: every child in [`get_children`]'s order,
    /// as a `&mut` slot; the first error ends the walk.
    pub fn try_visit_children_mut<E>(
        &mut self,
        mut f: impl FnMut(&mut TermId) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
        TermKind::Sequence(_, args) => {
            for a in args {
                f(a)?;
            }
        }
        // Nullary
        TermKind::True
        | TermKind::False
        | TermKind::IntConst(_)
        | TermKind::RealConst(_)
        | TermKind::BitVecConst { .. }
        | TermKind::FfConst { .. }
        | TermKind::StringLit(_)
        // The empty set's only payload is its sort, which is not a child;
        // the same holds for the universe set.
        | TermKind::SetEmpty(_)
        | TermKind::SetUniv(_)
        // The empty bag's only payload is its sort, like the empty set's.
        | TermKind::BagEmpty(_)
        | TermKind::Var(_) => {}

        // Unary
        TermKind::Not(a)
        | TermKind::Neg(a)
| TermKind::Exp(a)
        | TermKind::Log(a)
        | TermKind::Sin(a)
        | TermKind::Cos(a)
        | TermKind::Atan(a)
        | TermKind::Sqrt(a)
        | TermKind::BvNot(a)
        | TermKind::FfNeg(a)
        | TermKind::StrLen(a)
        | TermKind::StrToInt(a)
        | TermKind::IntToStr(a)
        | TermKind::StrToCode(a)
        | TermKind::SetSingleton(a)
        | TermKind::SetCard(a)
        | TermKind::SetComplement(a)
        | TermKind::SetChoose(a)
        | TermKind::SetRelTranspose(a)
        | TermKind::SetRelIden(a)
        | TermKind::BagCard(a)
        | TermKind::BagSetof(a)
        | TermKind::BagChoose(a)
        | TermKind::BagMap { bag: a, .. }
        | TermKind::BagFilter { bag: a, .. }
        | TermKind::StrFromCode(a) => {
            f(a)?;
        }

        // `bag.fold f t b`: the initial accumulator and the domain bag
        // are children; the function is a bare symbol, like `bag.map`'s.
        TermKind::BagFold { init, bag, .. } => {
            f(init)?;
            f(bag)?;
        }

        TermKind::BvExtract { arg, .. } => {
            f(arg)?;
        }

        // Binary
        TermKind::Implies(a, b)
        | TermKind::Xor(a, b)
        | TermKind::Eq(a, b)
        | TermKind::Sub(a, b)
        | TermKind::Div(a, b)
        | TermKind::Mod(a, b)
        | TermKind::Lt(a, b)
        | TermKind::Le(a, b)
        | TermKind::Gt(a, b)
        | TermKind::Ge(a, b)
        | TermKind::SetUnion(a, b)
        | TermKind::SetInter(a, b)
        | TermKind::SetMinus(a, b)
        | TermKind::SetMember(a, b)
        | TermKind::BagMake(a, b)
        | TermKind::BagUnionMax(a, b)
        | TermKind::BagUnionDisjoint(a, b)
        | TermKind::BagInterMin(a, b)
        | TermKind::BagDifferenceSubtract(a, b)
        | TermKind::BagDifferenceRemove(a, b)
        | TermKind::BagMember(a, b)
        | TermKind::BagSubbag(a, b)
        | TermKind::BagCount(a, b)
        | TermKind::SetRelJoin(a, b)        | TermKind::SetRelProduct(a, b)
        | TermKind::SetSubset(a, b)
        | TermKind::Select(a, b)
        | TermKind::StrConcat(a, b)
        | TermKind::StrAt(a, b)
        | TermKind::StrContains(a, b)
        | TermKind::StrPrefixOf(a, b)
        | TermKind::StrSuffixOf(a, b)
        | TermKind::StrInRe(a, b)
        | TermKind::StrLt(a, b)
        | TermKind::StrLe(a, b)
        | TermKind::BvConcat(a, b)
        | TermKind::BvAnd(a, b)
        | TermKind::BvOr(a, b)
        | TermKind::BvXor(a, b)
        | TermKind::BvAdd(a, b)
        | TermKind::BvSub(a, b)
        | TermKind::BvMul(a, b)
        | TermKind::BvUdiv(a, b)
        | TermKind::BvSdiv(a, b)
        | TermKind::BvUrem(a, b)
        | TermKind::BvSrem(a, b)
        | TermKind::BvShl(a, b)
        | TermKind::BvLshr(a, b)
        | TermKind::BvAshr(a, b)
        | TermKind::BvUlt(a, b)
        | TermKind::BvUle(a, b)
        | TermKind::BvSlt(a, b)
        | TermKind::BvSle(a, b) => {
            f(a)?;
            f(b)?;
        }

        // Ternary
        TermKind::Ite(c, t, e)
        | TermKind::Store(c, t, e)
        | TermKind::StrSubstr(c, t, e)
        | TermKind::StrIndexOf(c, t, e)
        | TermKind::StrReplace(c, t, e)
        | TermKind::StrReplaceAll(c, t, e)
        | TermKind::StrReplaceRe(c, t, e)
        | TermKind::StrReplaceReAll(c, t, e) => {
            f(c)?;
            f(t)?;
            f(e)?;
        }

        // N-ary
        TermKind::And(args)
        | TermKind::Or(args)
        | TermKind::Add(args)
        | TermKind::Mul(args)
        | TermKind::Distinct(args)
        | TermKind::FfAdd(args)
        | TermKind::FfMul(args)
        | TermKind::FfBitsum(args) => {
            for a in args {
                f(a)?;
            }
        }

        // Function application
        TermKind::Apply { args, .. } => {
            for a in args {
                f(a)?;
            }
        }

        // Algebraic datatypes
        TermKind::DtConstructor { args, .. } => {
            for a in args {
                f(a)?;
            }
        }
        TermKind::DtTester { arg, .. } | TermKind::DtSelector { arg, .. } => {
            f(arg)?;
        }

        // Quantifiers
        TermKind::Forall { body, .. } | TermKind::Exists { body, .. } => {
            f(body)?;
        }

        // Let bindings
        TermKind::Let { bindings, body } => {
            for value in bindings.iter_mut().map(|b| &mut b.1) {
                f(value)?;
            }
            f(body)?;
        }

        // Floating-point literals have no children
        TermKind::FpLit { .. }
        | TermKind::FpPlusInfinity { .. }
        | TermKind::FpMinusInfinity { .. }
        | TermKind::FpPlusZero { .. }
        | TermKind::FpMinusZero { .. }
        | TermKind::FpNaN { .. } => {}

        // Unary FP operations
        TermKind::FpAbs(a)
        | TermKind::FpNeg(a)
        | TermKind::FpSqrt(_, a)
        | TermKind::FpRoundToIntegral(_, a)
        | TermKind::FpIsNormal(a)
        | TermKind::FpIsSubnormal(a)
        | TermKind::FpIsZero(a)
        | TermKind::FpIsInfinite(a)
        | TermKind::FpIsNaN(a)
        | TermKind::FpIsNegative(a)
        | TermKind::FpIsPositive(a)
        | TermKind::FpToReal(a)
        | TermKind::FpToFp { arg: a, .. }
        | TermKind::FpToSBV { arg: a, .. }
        | TermKind::FpToUBV { arg: a, .. }
        | TermKind::RealToFp { arg: a, .. }
        | TermKind::SBVToFp { arg: a, .. }
        | TermKind::UBVToFp { arg: a, .. } => {
            f(a)?;
        }

        // Binary FP operations
        TermKind::FpAdd(_, a, b)
        | TermKind::FpSub(_, a, b)
        | TermKind::FpMul(_, a, b)
        | TermKind::FpDiv(_, a, b)
        | TermKind::FpRem(a, b)
        | TermKind::FpMin(a, b)
        | TermKind::FpMax(a, b)
        | TermKind::FpLeq(a, b)
        | TermKind::FpLt(a, b)
        | TermKind::FpGeq(a, b)
        | TermKind::FpGt(a, b)
        | TermKind::FpEq(a, b) => {
            f(a)?;
            f(b)?;
        }

        // Ternary FP operations
        TermKind::FpFma(_, a, b, c) => {
            f(a)?;
            f(b)?;
            f(c)?;
        }

        // Match expression
        TermKind::Match { scrutinee, cases } => {
            f(scrutinee)?;
            for case in cases {
                f(&mut case.body)?;
            }
        }
        }
        Ok(())
    }

    /// [`Self::try_visit_children_mut`] without the mutation: every child,
    /// in [`get_children`]'s order, by value.
    pub fn for_each_child(&self, mut f: impl FnMut(TermId)) {
        match self {
        TermKind::Sequence(_, args) => {
            for &a in args {
                f(a);
            }
        }
        // Nullary
        TermKind::True
        | TermKind::False
        | TermKind::IntConst(_)
        | TermKind::RealConst(_)
        | TermKind::BitVecConst { .. }
        | TermKind::FfConst { .. }
        | TermKind::StringLit(_)
        // The empty set's only payload is its sort, which is not a child;
        // the same holds for the universe set.
        | TermKind::SetEmpty(_)
        | TermKind::SetUniv(_)
        // The empty bag's only payload is its sort, like the empty set's.
        | TermKind::BagEmpty(_)
        | TermKind::Var(_) => {}

        // Unary
        TermKind::Not(a)
        | TermKind::Neg(a)
| TermKind::Exp(a)
        | TermKind::Log(a)
        | TermKind::Sin(a)
        | TermKind::Cos(a)
        | TermKind::Atan(a)
        | TermKind::Sqrt(a)
        | TermKind::BvNot(a)
        | TermKind::FfNeg(a)
        | TermKind::StrLen(a)
        | TermKind::StrToInt(a)
        | TermKind::IntToStr(a)
        | TermKind::StrToCode(a)
        | TermKind::SetSingleton(a)
        | TermKind::SetCard(a)
        | TermKind::SetComplement(a)
        | TermKind::SetChoose(a)
        | TermKind::SetRelTranspose(a)
        | TermKind::SetRelIden(a)
        | TermKind::BagCard(a)
        | TermKind::BagSetof(a)
        | TermKind::BagChoose(a)
        | TermKind::BagMap { bag: a, .. }
        | TermKind::BagFilter { bag: a, .. }
        | TermKind::StrFromCode(a) => {
            f(*a);
        }

        // `bag.fold f t b`: the initial accumulator and the domain bag
        // are children; the function is a bare symbol, like `bag.map`'s.
        TermKind::BagFold { init, bag, .. } => {
            f(*init);
            f(*bag);
        }

        TermKind::BvExtract { arg, .. } => {
            f(*arg);
        }

        // Binary
        TermKind::Implies(a, b)
        | TermKind::Xor(a, b)
        | TermKind::Eq(a, b)
        | TermKind::Sub(a, b)
        | TermKind::Div(a, b)
        | TermKind::Mod(a, b)
        | TermKind::Lt(a, b)
        | TermKind::Le(a, b)
        | TermKind::Gt(a, b)
        | TermKind::Ge(a, b)
        | TermKind::SetUnion(a, b)
        | TermKind::SetInter(a, b)
        | TermKind::SetMinus(a, b)
        | TermKind::SetMember(a, b)
        | TermKind::BagMake(a, b)
        | TermKind::BagUnionMax(a, b)
        | TermKind::BagUnionDisjoint(a, b)
        | TermKind::BagInterMin(a, b)
        | TermKind::BagDifferenceSubtract(a, b)
        | TermKind::BagDifferenceRemove(a, b)
        | TermKind::BagMember(a, b)
        | TermKind::BagSubbag(a, b)
        | TermKind::BagCount(a, b)
        | TermKind::SetRelJoin(a, b)        | TermKind::SetRelProduct(a, b)
        | TermKind::SetSubset(a, b)
        | TermKind::Select(a, b)
        | TermKind::StrConcat(a, b)
        | TermKind::StrAt(a, b)
        | TermKind::StrContains(a, b)
        | TermKind::StrPrefixOf(a, b)
        | TermKind::StrSuffixOf(a, b)
        | TermKind::StrInRe(a, b)
        | TermKind::StrLt(a, b)
        | TermKind::StrLe(a, b)
        | TermKind::BvConcat(a, b)
        | TermKind::BvAnd(a, b)
        | TermKind::BvOr(a, b)
        | TermKind::BvXor(a, b)
        | TermKind::BvAdd(a, b)
        | TermKind::BvSub(a, b)
        | TermKind::BvMul(a, b)
        | TermKind::BvUdiv(a, b)
        | TermKind::BvSdiv(a, b)
        | TermKind::BvUrem(a, b)
        | TermKind::BvSrem(a, b)
        | TermKind::BvShl(a, b)
        | TermKind::BvLshr(a, b)
        | TermKind::BvAshr(a, b)
        | TermKind::BvUlt(a, b)
        | TermKind::BvUle(a, b)
        | TermKind::BvSlt(a, b)
        | TermKind::BvSle(a, b) => {
            f(*a);
            f(*b);
        }

        // Ternary
        TermKind::Ite(c, t, e)
        | TermKind::Store(c, t, e)
        | TermKind::StrSubstr(c, t, e)
        | TermKind::StrIndexOf(c, t, e)
        | TermKind::StrReplace(c, t, e)
        | TermKind::StrReplaceAll(c, t, e)
        | TermKind::StrReplaceRe(c, t, e)
        | TermKind::StrReplaceReAll(c, t, e) => {
            f(*c);
            f(*t);
            f(*e);
        }

        // N-ary
        TermKind::And(args)
        | TermKind::Or(args)
        | TermKind::Add(args)
        | TermKind::Mul(args)
        | TermKind::Distinct(args)
        | TermKind::FfAdd(args)
        | TermKind::FfMul(args)
        | TermKind::FfBitsum(args) => {
            for &a in args {
                f(a);
            }
        }

        // Function application
        TermKind::Apply { args, .. } => {
            for &a in args {
                f(a);
            }
        }

        // Algebraic datatypes
        TermKind::DtConstructor { args, .. } => {
            for &a in args {
                f(a);
            }
        }
        TermKind::DtTester { arg, .. } | TermKind::DtSelector { arg, .. } => {
            f(*arg);
        }

        // Quantifiers
        TermKind::Forall { body, .. } | TermKind::Exists { body, .. } => {
            f(*body);
        }

        // Let bindings
        TermKind::Let { bindings, body } => {
            for (_, value) in bindings {
                f(*value);
            }
            f(*body);
        }

        // Floating-point literals have no children
        TermKind::FpLit { .. }
        | TermKind::FpPlusInfinity { .. }
        | TermKind::FpMinusInfinity { .. }
        | TermKind::FpPlusZero { .. }
        | TermKind::FpMinusZero { .. }
        | TermKind::FpNaN { .. } => {}

        // Unary FP operations
        TermKind::FpAbs(a)
        | TermKind::FpNeg(a)
        | TermKind::FpSqrt(_, a)
        | TermKind::FpRoundToIntegral(_, a)
        | TermKind::FpIsNormal(a)
        | TermKind::FpIsSubnormal(a)
        | TermKind::FpIsZero(a)
        | TermKind::FpIsInfinite(a)
        | TermKind::FpIsNaN(a)
        | TermKind::FpIsNegative(a)
        | TermKind::FpIsPositive(a)
        | TermKind::FpToReal(a)
        | TermKind::FpToFp { arg: a, .. }
        | TermKind::FpToSBV { arg: a, .. }
        | TermKind::FpToUBV { arg: a, .. }
        | TermKind::RealToFp { arg: a, .. }
        | TermKind::SBVToFp { arg: a, .. }
        | TermKind::UBVToFp { arg: a, .. } => {
            f(*a);
        }

        // Binary FP operations
        TermKind::FpAdd(_, a, b)
        | TermKind::FpSub(_, a, b)
        | TermKind::FpMul(_, a, b)
        | TermKind::FpDiv(_, a, b)
        | TermKind::FpRem(a, b)
        | TermKind::FpMin(a, b)
        | TermKind::FpMax(a, b)
        | TermKind::FpLeq(a, b)
        | TermKind::FpLt(a, b)
        | TermKind::FpGeq(a, b)
        | TermKind::FpGt(a, b)
        | TermKind::FpEq(a, b) => {
            f(*a);
            f(*b);
        }

        // Ternary FP operations
        TermKind::FpFma(_, a, b, c) => {
            f(*a);
            f(*b);
            f(*c);
        }

        // Match expression
        TermKind::Match { scrutinee, cases } => {
            f(*scrutinee);
            for case in cases {
                f(case.body);
            }
        }
        }
    }
}

/// Collect all subterms (including the term itself) in post-order
#[must_use]
pub fn collect_subterms(term_id: TermId, manager: &TermManager) -> Vec<TermId> {
    struct Collector {
        subterms: Vec<TermId>,
    }

    impl TermVisitor for Collector {
        fn visit_post(&mut self, term_id: TermId, _manager: &TermManager) {
            // `traverse`'s dedup already guarantees exactly one post-visit
            // per distinct term (a shared child's re-pre-visit continues
            // without pushing another post frame), so no second visited
            // set is needed here – the historical one was dead weight.
            self.subterms.push(term_id);
        }
    }

    let mut collector = Collector {
        subterms: Vec::new(),
    };

    let _ = traverse(term_id, manager, &mut collector);
    collector.subterms
}

/// Collect all free variables in a term.
///
/// Delegates to [`TermManager::free_vars`], which does the actual
/// (name, sort)-aware, capture-scope-correct walk with an explicit heap
/// stack. This function used to carry its own independent implementation
/// built directly on [`traverse`]'s generic, globally-memoized visitor,
/// but that turned out to have two correctness bugs:
///
/// * Shadowing was tracked by variable *name* alone, ignoring sort, so a
///   bound `x: Bool` in an enclosing scope could incorrectly shadow an
///   unrelated, differently-sorted free `x: Int`.
/// * `traverse`'s visited set is global and unconditional: once a shared
///   subterm (structural sharing under hash-consing) was walked once
///   *while under a binder* that happened to shadow one of its
///   variables, revisiting that exact subterm later from an unshadowed
///   position would be skipped as "already visited", silently dropping a
///   genuinely free occurrence.
///
/// Both bugs matter here specifically: this function is called by
/// `TermManager::prepare_binder_subst` (capture-avoiding substitution's
/// name-avoidance computation) and by `nixie-solver`'s MBQI instantiation
/// checking, which rejects a grounding substitution if a bound variable
/// it meant to eliminate is still reported free in the result -- an
/// under-reported free-variable set there would let a not-fully-grounded
/// lemma silently pass. Rather than fix this independent implementation
/// in place and risk it diverging from `TermManager::free_vars` again
/// later (this crate has hit that exact hazard before with this same
/// module's [`map_terms`] and its retired `transform_children`), this now
/// simply reuses the one, already-hardened implementation.
///
/// # Trigger patterns are *not* included
///
/// Like [`get_children`] (and therefore like every generic walk in this
/// module), this ignores a `Forall`/`Exists` node's `patterns` field, so a
/// variable occurring only inside an SMT-LIB `:pattern` / trigger
/// annotation is not reported. Callers whose result drives a decision
/// about variable *names* -- capture avoidance, fresh-name choice,
/// groundedness of an instantiation -- must use
/// [`collect_free_vars_including_patterns`] instead, because a name that
/// is invisible here can still be captured. That includes
/// `TermManager::prepare_binder_subst` and `nixie-solver`'s MBQI grounding
/// guard, both of which have been switched over.
#[must_use]
pub fn collect_free_vars(term_id: TermId, manager: &TermManager) -> FxHashSet<TermId> {
    manager.free_vars(term_id).into_iter().collect()
}

/// Collect all free variables in a term, including occurrences that appear
/// only inside `Forall`/`Exists` trigger patterns.
///
/// Delegates to [`TermManager::free_vars_including_patterns`]; see
/// [`collect_free_vars`] for the non-pattern-aware variant and for why
/// both exist.
///
/// Use this one whenever the answer decides something about variable
/// *names*: over-reporting a free variable merely makes substitution pick
/// a different fresh name, whereas under-reporting silently captures a
/// live occurrence.
#[must_use]
pub fn collect_free_vars_including_patterns(
    term_id: TermId,
    manager: &TermManager,
) -> FxHashSet<TermId> {
    manager
        .free_vars_including_patterns(term_id)
        .into_iter()
        .collect()
}

/// Count the number of nodes in the term DAG
#[must_use]
pub fn count_nodes(term_id: TermId, manager: &TermManager) -> usize {
    collect_subterms(term_id, manager).len()
}

/// Compute the depth (height) of a term
#[must_use]
pub fn compute_depth(term_id: TermId, manager: &TermManager) -> usize {
    struct DepthCalculator {
        depths: crate::prelude::FxHashMap<TermId, usize>,
    }

    impl TermVisitor for DepthCalculator {
        fn visit_post(&mut self, term_id: TermId, manager: &TermManager) {
            if let Some(term) = manager.get(term_id) {
                let children = get_children(&term.kind);
                let max_child_depth = children
                    .iter()
                    .filter_map(|&child| self.depths.get(&child))
                    .max()
                    .unwrap_or(&0);
                self.depths.insert(term_id, max_child_depth + 1);
            }
        }
    }

    let mut calculator = DepthCalculator {
        depths: crate::prelude::FxHashMap::default(),
    };

    let _ = traverse(term_id, manager, &mut calculator);
    calculator.depths.get(&term_id).copied().unwrap_or(0)
}

/// Check if a term contains a specific subterm
#[must_use]
pub fn contains_term(haystack: TermId, needle: TermId, manager: &TermManager) -> bool {
    struct ContainsChecker {
        needle: TermId,
        found: bool,
    }

    impl TermVisitor for ContainsChecker {
        fn visit_pre(&mut self, term_id: TermId, _manager: &TermManager) -> VisitorAction {
            if term_id == self.needle {
                self.found = true;
                VisitorAction::Stop
            } else {
                VisitorAction::Continue
            }
        }
    }

    let mut checker = ContainsChecker {
        needle,
        found: false,
    };

    let _ = traverse(haystack, manager, &mut checker);
    checker.found
}

/// Map a function over all subterms (bottom-up).
///
/// `f` is offered every subterm (post-order, each visited once); returning
/// `Some(new_id)` replaces that subterm everywhere it occurs, `None` leaves
/// it as-is (its own children may still have been replaced).
///
/// This delegates the actual rebuild to `TermManager::substitute` -- the
/// single exhaustive, capture-avoiding implementation of "rebuild a term
/// given a subterm replacement map" in `TermManager::substitute`.
/// Previously this function carried its own parallel match over every
/// `TermKind` variant (`transform_children`); keeping two such matches in
/// sync is a soundness hazard (a variant added to one and missed in the
/// other silently drops rewrites), and the duplicate additionally lacked
/// `substitute`'s capture-avoidance for `Forall`/`Exists`/`Let`/`Match`
/// binders, so replacing a subterm that happens to share a hash-consed
/// `Var` id with some binder's bound variable name could have captured it.
pub fn map_terms<F>(term_id: TermId, manager: &mut TermManager, mut f: F) -> TermId
where
    F: FnMut(TermId, &TermManager) -> Option<TermId>,
{
    use crate::prelude::FxHashMap;

    let subterms = collect_subterms(term_id, manager);
    let mut direct: FxHashMap<TermId, TermId> = FxHashMap::default();
    for &subterm_id in &subterms {
        if let Some(new_id) = f(subterm_id, manager) {
            direct.insert(subterm_id, new_id);
        }
    }

    if direct.is_empty() {
        return term_id;
    }

    manager.substitute(term_id, &direct)
}

#[cfg(test)]
mod tests;

// ======= structural walks the solver's theory passes share =======
// Moved from nixie-solver/src/solver/term_walk.rs (issue #61): pure
// `TermKind` functions, so a theory module in nixie-theories walks terms
// the same way the solver does.

/// Push every immediate sub-term of `kind` onto `out`.
///
/// This is a fully generic structural walk used by the FP and string
/// atom-presence detectors; it deliberately traverses through *all*
/// compound kinds (Boolean, arithmetic, bit-vector, array, datatype,
/// quantifier, FP, and string) so that a theory atom nested arbitrarily
/// deep is still discovered.
pub fn structural_children(kind: &TermKind, out: &mut Vec<TermId>) {
    match kind {
        // Single sub-term
        TermKind::Not(a)
        | TermKind::Neg(a)
        | TermKind::BvNot(a)
        | TermKind::StrLen(a)
        | TermKind::StrToInt(a)
        | TermKind::IntToStr(a)
        | TermKind::StrToCode(a)
        | TermKind::StrFromCode(a)
        | TermKind::FpAbs(a)
        | TermKind::FpNeg(a)
        | TermKind::FpToReal(a)
        | TermKind::FpIsNormal(a)
        | TermKind::FpIsSubnormal(a)
        | TermKind::FpIsZero(a)
        | TermKind::FpIsInfinite(a)
        | TermKind::FpIsNaN(a)
        | TermKind::FpIsNegative(a)
        | TermKind::FpIsPositive(a)
        | TermKind::FpSqrt(_, a)
        | TermKind::FpRoundToIntegral(_, a)
        // The six transcendental constructors carry exactly one arithmetic
        // sub-term; omitting them here silently hid every term under a
        // transcendental from every structural walk (found by the trans
        // UF gate: `(exp (f x))` reported no `Apply` child).
        | TermKind::Exp(a)
        | TermKind::Log(a)
        | TermKind::Sin(a)
        | TermKind::Cos(a)
        | TermKind::Atan(a)
        | TermKind::Sqrt(a) => out.push(*a),
        TermKind::BvExtract { arg, .. }
        | TermKind::DtTester { arg, .. }
        | TermKind::DtSelector { arg, .. }
        | TermKind::FpToFp { arg, .. }
        | TermKind::FpToSBV { arg, .. }
        | TermKind::FpToUBV { arg, .. }
        | TermKind::RealToFp { arg, .. }
        | TermKind::SBVToFp { arg, .. }
        | TermKind::UBVToFp { arg, .. } => out.push(*arg),
        // Two sub-terms
        TermKind::Xor(a, b)
        | TermKind::Implies(a, b)
        | TermKind::Eq(a, b)
        | TermKind::Sub(a, b)
        | TermKind::Div(a, b)
        | TermKind::Mod(a, b)
        | TermKind::Lt(a, b)
        | TermKind::Le(a, b)
        | TermKind::Gt(a, b)
        | TermKind::Ge(a, b)
        | TermKind::BvConcat(a, b)
        | TermKind::BvAnd(a, b)
        | TermKind::BvOr(a, b)
        | TermKind::BvXor(a, b)
        | TermKind::BvAdd(a, b)
        | TermKind::BvSub(a, b)
        | TermKind::BvMul(a, b)
        | TermKind::BvUdiv(a, b)
        | TermKind::BvSdiv(a, b)
        | TermKind::BvUrem(a, b)
        | TermKind::BvSrem(a, b)
        | TermKind::BvShl(a, b)
        | TermKind::BvLshr(a, b)
        | TermKind::BvAshr(a, b)
        | TermKind::BvUlt(a, b)
        | TermKind::BvUle(a, b)
        | TermKind::BvSlt(a, b)
        | TermKind::BvSle(a, b)
        | TermKind::Select(a, b)
        | TermKind::StrConcat(a, b)
        | TermKind::StrAt(a, b)
        | TermKind::StrContains(a, b)
        | TermKind::StrPrefixOf(a, b)
        | TermKind::StrSuffixOf(a, b)
        | TermKind::StrInRe(a, b)
        | TermKind::StrLt(a, b)
        | TermKind::StrLe(a, b)
        | TermKind::FpRem(a, b)
        | TermKind::FpMin(a, b)
        | TermKind::FpMax(a, b)
        | TermKind::FpLeq(a, b)
        | TermKind::FpLt(a, b)
        | TermKind::FpGeq(a, b)
        | TermKind::FpGt(a, b)
        | TermKind::FpEq(a, b) => {
            out.push(*a);
            out.push(*b);
        }
        TermKind::FpAdd(_, a, b)
        | TermKind::FpSub(_, a, b)
        | TermKind::FpMul(_, a, b)
        | TermKind::FpDiv(_, a, b) => {
            out.push(*a);
            out.push(*b);
        }
        // Three sub-terms
        TermKind::Ite(a, b, c)
        | TermKind::Store(a, b, c)
        | TermKind::StrSubstr(a, b, c)
        | TermKind::StrIndexOf(a, b, c)
        | TermKind::StrReplace(a, b, c)
        | TermKind::StrReplaceAll(a, b, c)
        | TermKind::StrReplaceRe(a, b, c)
        | TermKind::StrReplaceReAll(a, b, c) => {
            out.push(*a);
            out.push(*b);
            out.push(*c);
        }
        TermKind::FpFma(_, a, b, c) => {
            out.push(*a);
            out.push(*b);
            out.push(*c);
        }
        // Variadic
        TermKind::And(args)
        | TermKind::Or(args)
        | TermKind::Distinct(args)
        | TermKind::Add(args)
        | TermKind::Mul(args)
        | TermKind::Apply { args, .. }
        | TermKind::DtConstructor { args, .. } => {
            for &arg in args.iter() {
                out.push(arg);
            }
        }
        // Quantifiers / binders
        TermKind::Forall { body, .. } | TermKind::Exists { body, .. } => out.push(*body),
        TermKind::Let { bindings, body } => {
            for &(_, value) in bindings.iter() {
                out.push(value);
            }
            out.push(*body);
        }
        TermKind::Match { scrutinee, cases } => {
            out.push(*scrutinee);
            for case in cases.iter() {
                out.push(case.body);
            }
        }
        // Leaves (constants, variables, FP special values) – no sub-terms.
        _ => {}
    }
}

/// The sub-terms of `kind` that are **unconditionally asserted**, given that
/// `kind` itself is asserted with polarity `positive`, each paired with its own
/// polarity.
///
/// # Why this exists
///
/// The `check_*.rs` modules host per-theory *definite-conflict* collectors: they
/// harvest facts out of the assertion set and, when a check fires, the solver
/// answers `Unsat` outright. Such a collector may only ever record facts that
/// the assertion set genuinely entails, so it may only descend through nodes
/// that preserve unconditional assertedness. Getting that wrong yields a false
/// `Unsat` on a satisfiable formula – a soundness bug that has now been found
/// independently in the string, bit-vector, datatype, array and floating-point
/// collectors. This function is the single place that rule is written down.
///
/// # The rule
///
/// * `And` at positive polarity – every conjunct is asserted, at positive
///   polarity.
/// * `And` at **negative** polarity – *nothing*. `(not (and a b))` is
///   `(or (not a) (not b))`, a disjunction, so neither conjunct is entailed.
///   This is the de Morgan trap that a naive `in_positive_context` pass-through
///   falls into.
/// * `Or` at negative polarity – every disjunct is asserted negatively, since
///   `(not (or a b))` is `(and (not a) (not b))`.
/// * `Or` at positive polarity – *nothing*; a disjunct is conditional.
/// * `Not` – the body, with the polarity flipped.
/// * Everything else – *nothing*. In particular `Eq`, `Implies`, `Xor` and
///   `Ite` are all polarity boundaries. `Eq` deserves the emphasis: this AST has
///   no `Iff`, so a Boolean `(= a b)` is a `TermKind::Eq`, and it is satisfied
///   just as well with *both* operands false – neither operand is entailed.
///
/// A collector that needs to reach conditional sub-terms for a different
/// purpose (enumerating conversion terms, discovering theory atoms) must use a
/// separate walk that cannot write into the conflict maps – see
/// `check_array.rs`'s `collect_facts` flag and `check_fp.rs`'s
/// `collect_fp_constraints_extended_recurse`.
pub fn asserted_children(kind: &TermKind, positive: bool) -> Vec<(TermId, bool)> {
    match kind {
        TermKind::And(args) if positive => args.iter().map(|&arg| (arg, true)).collect(),
        TermKind::Or(args) if !positive => args.iter().map(|&arg| (arg, false)).collect(),
        TermKind::Not(inner) => vec![(*inner, !positive)],
        _ => Vec::new(),
    }
}

/// The immediate sub-terms [`asserted_children`] deliberately does not reach
/// because their position makes them conditional: the conjuncts of a negated
/// `and`, the disjuncts of a positive `or`, and *every* child of a polarity
/// boundary proper (`eq`/`implies`/`xor`/`ite`, and all theory atoms).
///
/// This is a *notice* walk's input: nothing below these children is entailed,
/// so no fact may be registered from them – but a quantifier hiding there still
/// constrains the goal, and the solver must not later certify a `sat` that
/// forgot it (see `Solver::unowned_quantifier_seen`).
pub fn boundary_children(kind: &TermKind, positive: bool) -> Vec<TermId> {
    match kind {
        TermKind::And(args) if !positive => args.iter().copied().collect(),
        TermKind::Or(args) if positive => args.iter().copied().collect(),
        TermKind::Not(_) => Vec::new(),
        // Registered (positive) or marked unowned (negative) by the caller;
        // the body is that quantifier's internal structure, not a boundary.
        TermKind::Forall { .. } | TermKind::Exists { .. } => Vec::new(),
        // `asserted_children` already reached every conjunct/disjunct.
        TermKind::And(_) | TermKind::Or(_) => Vec::new(),
        _ => crate::ast::get_children(kind).into_iter().collect(),
    }
}

#[cfg(test)]
mod term_walk_tests;
