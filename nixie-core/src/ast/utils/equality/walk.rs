//! The one walk behind [`super::structurally_equal`] and
//! [`super::alpha_equivalent`]: a comparison of two terms over a shared
//! work stack, exhaustive over [`TermKind`] with no wildcard arm, where
//! the two differ only at a bound variable's occurrence and at the three
//! binders – the [`BinderMode`].
//!
//! The outer match dispatches on `lt.kind` alone, so adding a new
//! `TermKind` variant is a compile error here rather than a silent `false`
//! from a `_` catch-all. Each arm then checks `rt.kind` against the same
//! variant (or variant-group); a genuine kind mismatch falls through that
//! inner check to `false`. Variants that share a field shape are grouped
//! with `|`; since an or-pattern cannot say which alternative fired, every
//! grouped arm re-checks `core::mem::discriminant(&lt.kind) ==
//! core::mem::discriminant(&rt.kind)` first, so `And([..])` is never
//! compared as `Or([..])`. `patterns` (the trigger hints on
//! `Forall` / `Exists`) are not compared – see the module docs in `mod.rs`.
//!
//! `visited` is keyed on the pair *and* the mode's environment: the same
//! pair of terms under two different bound-name correspondences is two
//! different questions (the alpha module's docs say why).

use super::shape;
use crate::ast::{TermId, TermKind, TermManager};
use crate::interner::Spur;
use crate::prelude::*;

/// How a comparison treats bound names: the whole difference between
/// structural equality (no renaming) and alpha-equivalence (a consistent
/// one).
pub(super) trait BinderMode: 'static {
    /// The correspondence carried through the walk.
    type Env: Clone + Eq + core::hash::Hash + Default;
    /// Whether a `Var` occurrence `lhs_name` on the left is `rhs_name` on
    /// the right, under the correspondence `env`.
    fn var(env: &Self::Env, lhs_name: Spur, rhs_name: Spur) -> bool;
    /// The correspondence for the bodies of two binders whose bound names
    /// are `lhs_names` and `rhs_names` (same length), or `None` when the
    /// binders do not correspond.
    fn bind(
        env: &Self::Env,
        lhs_names: impl ExactSizeIterator<Item = Spur>,
        rhs_names: impl ExactSizeIterator<Item = Spur>,
    ) -> Option<Self::Env>;
}

/// Two terms under one [`BinderMode`]: equal node for node, each child
/// pair compared with the correspondence its binders establish.
pub(super) fn terms_equal<M: BinderMode>(lhs: TermId, rhs: TermId, manager: &TermManager) -> bool {
    let mut visited: FxHashSet<(TermId, TermId, M::Env)> = FxHashSet::default();
    let mut stack: Vec<(TermId, TermId, M::Env)> = vec![(lhs, rhs, M::Env::default())];

    while let Some((l, r, env)) = stack.pop() {
        if l == r {
            continue;
        }
        // Keyed on the environment too -- see the module docs above for why
        // `(TermId, TermId)` alone is not a sound memoization key here.
        if !visited.insert((l, r, env.clone())) {
            continue;
        }

        let lhs_term = manager.get(l);
        let rhs_term = manager.get(r);

        match (lhs_term, rhs_term) {
            (None, None) => {}
            (Some(lt), Some(rt)) if lt.sort != rt.sort => return false,
            (Some(lt), Some(rt)) => {
                match &lt.kind {
                    TermKind::Sequence(op, a) => {
                        let TermKind::Sequence(other, b) = &rt.kind else {
                            return false;
                        };
                        if op != other || a.len() != b.len() {
                            return false;
                        }
                        for (&x, &y) in a.iter().zip(b) {
                            stack.push((x, y, env.clone()));
                        }
                    }
                    TermKind::True => {
                        if !matches!(rt.kind, TermKind::True) {
                            return false;
                        }
                    }
                    // The carried sort is the whole payload.
                    TermKind::SetEmpty(a) => {
                        let TermKind::SetEmpty(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }
                    TermKind::SetUniv(a) => {
                        let TermKind::SetUniv(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }
                    // The carried sort is the whole payload.
                    TermKind::BagEmpty(a) => {
                        let TermKind::BagEmpty(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }
                    TermKind::False => {
                        if !matches!(rt.kind, TermKind::False) {
                            return false;
                        }
                    }
                    TermKind::IntConst(a) => {
                        let TermKind::IntConst(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }
                    TermKind::RealConst(a) => {
                        let TermKind::RealConst(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }
                    TermKind::BitVecConst {
                        value: v1,
                        width: w1,
                    } => {
                        let TermKind::BitVecConst {
                            value: v2,
                            width: w2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if v1 != v2 || w1 != w2 {
                            return false;
                        }
                    }
                    // A field numeral's identity is its (normalized)
                    // residue and its field – both interned, so the pair
                    // decides equality.
                    TermKind::FfConst {
                        value: v1,
                        field: f1,
                    } => {
                        let TermKind::FfConst {
                            value: v2,
                            field: f2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if v1 != v2 || f1 != f2 {
                            return false;
                        }
                    }
                    TermKind::StringLit(a) => {
                        let TermKind::StringLit(b) = &rt.kind else {
                            return false;
                        };
                        if a != b {
                            return false;
                        }
                    }

                    // The key case for alpha equivalence: consult the
                    // environment instead of comparing raw names.
                    TermKind::Var(a) => {
                        let TermKind::Var(b) = &rt.kind else {
                            return false;
                        };
                        if !M::var(&env, *a, *b) {
                            return false;
                        }
                    }

                    TermKind::Not(a)
                    | TermKind::Neg(a)
                    | TermKind::Exp(a)
                    | TermKind::Log(a)
                    | TermKind::Sin(a)
                    | TermKind::Cos(a)
                    | TermKind::Atan(a)
                    | TermKind::Sqrt(a)
                    | TermKind::BvNot(a)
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
                    | TermKind::StrFromCode(a)
                    | TermKind::FfNeg(a)
                    | TermKind::FpAbs(a)
                    | TermKind::FpNeg(a)
                    | TermKind::FpIsNormal(a)
                    | TermKind::FpIsSubnormal(a)
                    | TermKind::FpIsZero(a)
                    | TermKind::FpIsInfinite(a)
                    | TermKind::FpIsNaN(a)
                    | TermKind::FpIsNegative(a)
                    | TermKind::FpIsPositive(a)
                    | TermKind::FpToReal(a) => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some(b) = shape::unary_arg(&rt.kind) else {
                            return false;
                        };
                        stack.push((*a, b, env.clone()));
                    }

                    // `bag.fold f t b`: the function symbol is part of the
                    // identity; init and bag compare as children.
                    TermKind::BagFold {
                        func: f1,
                        init: i1,
                        bag: b1,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((f2, i2, b2)) = shape::fold_args(&rt.kind) else {
                            return false;
                        };
                        if *f1 != f2 {
                            return false;
                        }
                        stack.push((*i1, i2, env.clone()));
                        stack.push((*b1, b2, env.clone()));
                    }

                    // `bag.map f b` / `bag.filter p b`: the symbol is part
                    // of the identity (`bag.fold`'s discipline); the bag
                    // compares as a child.  Same conservative-`false` hole
                    // as the structural walk – see the comment there.
                    TermKind::BagMap {
                        func: f1,
                        ret: r1,
                        bag: b1,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((f2, r2, b2)) = shape::map_args(&rt.kind) else {
                            return false;
                        };
                        if *f1 != f2 || *r1 != r2 {
                            return false;
                        }
                        stack.push((*b1, b2, env.clone()));
                    }
                    TermKind::BagFilter { pred: p1, bag: b1 } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((p2, b2)) = shape::filter_args(&rt.kind) else {
                            return false;
                        };
                        if *p1 != p2 {
                            return false;
                        }
                        stack.push((*b1, b2, env.clone()));
                    }

                    TermKind::FpSqrt(rm1, a) | TermKind::FpRoundToIntegral(rm1, a) => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((rm2, b)) = shape::unary_rm_arg(&rt.kind) else {
                            return false;
                        };
                        if *rm1 != rm2 {
                            return false;
                        }
                        stack.push((*a, b, env.clone()));
                    }

                    TermKind::BvExtract {
                        high: h1,
                        low: l1,
                        arg: a1,
                    } => {
                        let TermKind::BvExtract {
                            high: h2,
                            low: l2,
                            arg: a2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if h1 != h2 || l1 != l2 {
                            return false;
                        }
                        stack.push((*a1, *a2, env.clone()));
                    }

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
                    | TermKind::SetUnion(a, b)
                    | TermKind::BagMake(a, b)
                    | TermKind::BagUnionMax(a, b)
                    | TermKind::BagUnionDisjoint(a, b)
                    | TermKind::BagInterMin(a, b)
                    | TermKind::BagDifferenceSubtract(a, b)
                    | TermKind::BagDifferenceRemove(a, b)
                    | TermKind::BagMember(a, b)
                    | TermKind::BagSubbag(a, b)
                    | TermKind::BagCount(a, b)
                    | TermKind::SetInter(a, b)
                    | TermKind::SetMinus(a, b)
                    | TermKind::SetMember(a, b)
                    | TermKind::SetRelJoin(a, b)
                    | TermKind::SetRelProduct(a, b)
                    | TermKind::SetSubset(a, b)
                    | TermKind::Select(a, b)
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
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((x, y)) = shape::binary_args(&rt.kind) else {
                            return false;
                        };
                        stack.push((*a, x, env.clone()));
                        stack.push((*b, y, env.clone()));
                    }

                    TermKind::FpAdd(rm1, a, b)
                    | TermKind::FpSub(rm1, a, b)
                    | TermKind::FpMul(rm1, a, b)
                    | TermKind::FpDiv(rm1, a, b) => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((rm2, x, y)) = shape::binary_rm_args(&rt.kind) else {
                            return false;
                        };
                        if *rm1 != rm2 {
                            return false;
                        }
                        stack.push((*a, x, env.clone()));
                        stack.push((*b, y, env.clone()));
                    }

                    TermKind::Ite(c, t, e)
                    | TermKind::Store(c, t, e)
                    | TermKind::StrSubstr(c, t, e)
                    | TermKind::StrIndexOf(c, t, e)
                    | TermKind::StrReplace(c, t, e)
                    | TermKind::StrReplaceAll(c, t, e)
                    | TermKind::StrReplaceRe(c, t, e)
                    | TermKind::StrReplaceReAll(c, t, e) => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some((x, y, z)) = shape::ternary_args(&rt.kind) else {
                            return false;
                        };
                        stack.push((*c, x, env.clone()));
                        stack.push((*t, y, env.clone()));
                        stack.push((*e, z, env.clone()));
                    }

                    TermKind::FpFma(rm1, a, b, c) => {
                        let TermKind::FpFma(rm2, x, y, z) = &rt.kind else {
                            return false;
                        };
                        if rm1 != rm2 {
                            return false;
                        }
                        stack.push((*a, *x, env.clone()));
                        stack.push((*b, *y, env.clone()));
                        stack.push((*c, *z, env.clone()));
                    }

                    TermKind::And(a)
                    | TermKind::Or(a)
                    | TermKind::Add(a)
                    | TermKind::Mul(a)
                    | TermKind::Distinct(a)
                    | TermKind::FfAdd(a)
                    | TermKind::FfMul(a)
                    | TermKind::FfBitsum(a) => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let Some(b) = shape::nary_args(&rt.kind) else {
                            return false;
                        };
                        if a.len() != b.len() {
                            return false;
                        }
                        for (&x, &y) in a.iter().zip(b.iter()) {
                            stack.push((x, y, env.clone()));
                        }
                    }

                    TermKind::Apply { func: f1, args: a1 } => {
                        let TermKind::Apply { func: f2, args: a2 } = &rt.kind else {
                            return false;
                        };
                        if f1 != f2 || a1.len() != a2.len() {
                            return false;
                        }
                        for (&x, &y) in a1.iter().zip(a2.iter()) {
                            stack.push((x, y, env.clone()));
                        }
                    }

                    TermKind::DtConstructor {
                        constructor: c1,
                        args: a1,
                    } => {
                        let TermKind::DtConstructor {
                            constructor: c2,
                            args: a2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if c1 != c2 || a1.len() != a2.len() {
                            return false;
                        }
                        for (&x, &y) in a1.iter().zip(a2.iter()) {
                            stack.push((x, y, env.clone()));
                        }
                    }

                    TermKind::DtTester {
                        constructor: c1,
                        arg: a1,
                    }
                    | TermKind::DtSelector {
                        selector: c1,
                        arg: a1,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let (c2, a2) = match &rt.kind {
                            TermKind::DtTester {
                                constructor: c,
                                arg: a,
                            }
                            | TermKind::DtSelector {
                                selector: c,
                                arg: a,
                            } => (c, *a),
                            _ => return false,
                        };
                        if c1 != c2 {
                            return false;
                        }
                        stack.push((*a1, a2, env.clone()));
                    }

                    TermKind::FpLit {
                        sign: s1,
                        exp: e1,
                        sig: g1,
                        eb: eb1,
                        sb: sb1,
                    } => {
                        let TermKind::FpLit {
                            sign: s2,
                            exp: e2,
                            sig: g2,
                            eb: eb2,
                            sb: sb2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if s1 != s2 || e1 != e2 || g1 != g2 || eb1 != eb2 || sb1 != sb2 {
                            return false;
                        }
                    }

                    TermKind::FpPlusInfinity { eb: eb1, sb: sb1 }
                    | TermKind::FpMinusInfinity { eb: eb1, sb: sb1 }
                    | TermKind::FpPlusZero { eb: eb1, sb: sb1 }
                    | TermKind::FpMinusZero { eb: eb1, sb: sb1 }
                    | TermKind::FpNaN { eb: eb1, sb: sb1 } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let (eb2, sb2) = match &rt.kind {
                            TermKind::FpPlusInfinity { eb, sb }
                            | TermKind::FpMinusInfinity { eb, sb }
                            | TermKind::FpPlusZero { eb, sb }
                            | TermKind::FpMinusZero { eb, sb }
                            | TermKind::FpNaN { eb, sb } => (*eb, *sb),
                            _ => return false,
                        };
                        if *eb1 != eb2 || *sb1 != sb2 {
                            return false;
                        }
                    }

                    TermKind::FpToFp {
                        rm: rm1,
                        arg: a1,
                        eb: eb1,
                        sb: sb1,
                    }
                    | TermKind::RealToFp {
                        rm: rm1,
                        arg: a1,
                        eb: eb1,
                        sb: sb1,
                    }
                    | TermKind::SBVToFp {
                        rm: rm1,
                        arg: a1,
                        eb: eb1,
                        sb: sb1,
                    }
                    | TermKind::UBVToFp {
                        rm: rm1,
                        arg: a1,
                        eb: eb1,
                        sb: sb1,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let (rm2, a2, eb2, sb2) = match &rt.kind {
                            TermKind::FpToFp { rm, arg, eb, sb }
                            | TermKind::RealToFp { rm, arg, eb, sb }
                            | TermKind::SBVToFp { rm, arg, eb, sb }
                            | TermKind::UBVToFp { rm, arg, eb, sb } => (*rm, *arg, *eb, *sb),
                            _ => return false,
                        };
                        if *rm1 != rm2 || *eb1 != eb2 || *sb1 != sb2 {
                            return false;
                        }
                        stack.push((*a1, a2, env.clone()));
                    }

                    TermKind::FpToSBV {
                        rm: rm1,
                        arg: a1,
                        width: w1,
                    }
                    | TermKind::FpToUBV {
                        rm: rm1,
                        arg: a1,
                        width: w1,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let (rm2, a2, w2) = match &rt.kind {
                            TermKind::FpToSBV { rm, arg, width }
                            | TermKind::FpToUBV { rm, arg, width } => (*rm, *arg, *width),
                            _ => return false,
                        };
                        if *rm1 != rm2 || *w1 != w2 {
                            return false;
                        }
                        stack.push((*a1, a2, env.clone()));
                    }

                    // Quantifiers: pair the two sides' bound variables
                    // positionally (after checking arity and, pairwise,
                    // sort) and record the correspondence in a scoped copy
                    // of `env` before descending into `body` -- this is the
                    // actual fix for alpha-equivalence recognition. Not
                    // recorded for `patterns` -- see the module docs in
                    // `mod.rs`.
                    TermKind::Forall {
                        vars: vars1,
                        body: body1,
                        patterns: _,
                    }
                    | TermKind::Exists {
                        vars: vars1,
                        body: body1,
                        patterns: _,
                    } => {
                        if core::mem::discriminant(&lt.kind) != core::mem::discriminant(&rt.kind) {
                            return false;
                        }
                        let (vars2, body2) = match &rt.kind {
                            TermKind::Forall {
                                vars,
                                body,
                                patterns: _,
                            }
                            | TermKind::Exists {
                                vars,
                                body,
                                patterns: _,
                            } => (vars, *body),
                            _ => return false,
                        };
                        if vars1.len() != vars2.len() {
                            return false;
                        }
                        if !vars1
                            .iter()
                            .zip(vars2.iter())
                            .all(|((_, s1), (_, s2))| s1 == s2)
                        {
                            return false;
                        }
                        // Pair the two sides' bound names positionally and
                        // let the mode decide whether they correspond and
                        // what the body's environment is.
                        let Some(scoped_env) = M::bind(
                            &env,
                            vars1.iter().map(|(n, _)| *n),
                            vars2.iter().map(|(n, _)| *n),
                        ) else {
                            return false;
                        };
                        stack.push((*body1, body2, scoped_env));
                    }

                    // Let bindings: value expressions are evaluated in the
                    // *outer* scope (SMT-LIB `let` is parallel/
                    // non-recursive -- bindings cannot see each other or the
                    // names being introduced), so they are pushed with the
                    // unmodified `env`; only `body` gets the scoped copy
                    // with the new correspondence recorded.
                    TermKind::Let {
                        bindings: b1,
                        body: body1,
                    } => {
                        let TermKind::Let {
                            bindings: b2,
                            body: body2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if b1.len() != b2.len() {
                            return false;
                        }
                        let Some(scoped_env) =
                            M::bind(&env, b1.iter().map(|(n, _)| *n), b2.iter().map(|(n, _)| *n))
                        else {
                            return false;
                        };
                        // The bound values live in the enclosing scope.
                        for (&(_, v1), &(_, v2)) in b1.iter().zip(b2.iter()) {
                            stack.push((v1, v2, env.clone()));
                        }
                        stack.push((*body1, *body2, scoped_env));
                    }

                    // Match expressions: each case's pattern bindings are
                    // scoped to that case's own body only -- a fresh clone
                    // per case, never accumulated across cases, so one
                    // case's bindings cannot leak into a sibling case.
                    TermKind::Match {
                        scrutinee: s1,
                        cases: c1,
                    } => {
                        let TermKind::Match {
                            scrutinee: s2,
                            cases: c2,
                        } = &rt.kind
                        else {
                            return false;
                        };
                        if c1.len() != c2.len() {
                            return false;
                        }
                        stack.push((*s1, *s2, env.clone()));
                        for (case1, case2) in c1.iter().zip(c2.iter()) {
                            if case1.constructor != case2.constructor
                                || case1.bindings.len() != case2.bindings.len()
                            {
                                return false;
                            }
                            let Some(scoped_env) = M::bind(
                                &env,
                                case1.bindings.iter().copied(),
                                case2.bindings.iter().copied(),
                            ) else {
                                return false;
                            };
                            stack.push((case1.body, case2.body, scoped_env));
                        }
                    }
                }
            }
            _ => return false,
        }
    }

    true
}
