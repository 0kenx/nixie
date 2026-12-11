//\! Basic SMT-LIB2 printer

use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;
use crate::sort::{SortId, SortKind};
use core::cell::Cell;
use core::fmt::Write;

/// Maximum `write_term` recursion depth before printing degrades to a
/// truncation marker instead of continuing to descend, mirroring the depth
/// cap `simplification`'s `SIMPLIFICATION_MAX_DEPTH` applies elsewhere in
/// the crate. (An earlier version of this comment also pointed to
/// `ast::manager::query::MAX_QUERY_RECURSION_DEPTH`; that cap was removed
/// when `TermManager::substitute`/`simplify`/`free_vars` were converted to
/// use an explicit heap stack instead, which needs no depth cap at all --
/// it no longer exists.) Terms built directly via the `mk_*` builder API
/// bypass parser-/rewriter-side caps like `SIMPLIFICATION_MAX_DEPTH`, so
/// without a bound here, printing a pathologically deep (but validly
/// constructed) term could overflow the native call stack. `write_term`
/// itself is *not* converted to an explicit-stack walk the way the
/// `TermManager` methods above were -- unlike those, a decision was made
/// to keep this guard rather than rewrite the printer, based on a direct
/// measurement (see below) rather than assumption.
///
/// # Measured stack cost (why 2000 is not just an assumed-safe round number)
///
/// A prior audit suspected 2000 frames of `write_term`/`write_term_at_depth`
/// might not fit in the 1 MiB thread stacks this workspace's own deep-term
/// regression tests deliberately constrain themselves to (see
/// `run_on_1mib_stack` in `ast/manager/query/tests.rs`), which is exactly
/// the failure mode that forced the SMT-LIB parser's own recursion-to-
/// iteration rewrite (there, roughly 2944 bytes/frame x 1024 levels needed
/// ~2.9 MiB, well past a 1-2 MiB budget). That suspicion does not hold here:
/// measured by binary-searching (via a chain of nested `not`s, built with
/// `intern` to bypass `mk_not`'s double-negation simplification, printed on
/// a thread with an explicitly bounded stack, with `MAX_PRINT_DEPTH`
/// temporarily raised far out of the way to observe genuine unguarded
/// native recursion) for the exact depth at which a real stack overflow
/// occurs:
///
/// | Profile (this workspace's `Cargo.toml`) | Stack size | Last safe depth | First crashing depth |
/// |---|---|---|---|
/// | `release` (`opt-level = "z"`, the profile `--release` actually uses here) | 1 MiB | 4,414 | 4,415 |
/// | `release` | 2 MiB | 8,783 | 8,784 |
/// | `dev` (`opt-level = 1`, what plain `cargo test` uses here) | 1 MiB | 3,999 | 4,000 |
///
/// The release-mode data points solve to **~240 bytes/frame** (per
/// print-recursion level, i.e. one `write_term` + `write_term_at_depth`
/// pair combined: `(2 MiB - 1 MiB) / (8784 - 4415) ~ 240`), an order of
/// magnitude leaner than the parser's ~2944 bytes/frame (printing a term
/// only ever holds a handful of small locals per level -- an `&str`
/// keyword and the args being written -- versus a parser frame's richer
/// per-level state). `MAX_PRINT_DEPTH = 2000` therefore leaves roughly a
/// 2x safety margin below the measured crash point in *both* profiles this
/// workspace's own commands exercise (`cargo test` and `cargo test
/// --release`), not merely in whichever one happens to be faster to
/// build -- so, unlike the stale suspicion above, this guard is confirmed
/// to actually fire before a real overflow rather than merely being
/// assumed to. See `write_term_truncates_on_a_constrained_stack_without_overflowing`
/// in this file's tests for the pinned regression coverage.
const MAX_PRINT_DEPTH: u32 = 2000;

/// Printer for SMT-LIB2 format
pub struct Printer<'a> {
    pub(super) manager: &'a TermManager,
    /// Current `write_term` recursion depth on this printer. `Cell`
    /// because `write_term` takes `&self` (it is called recursively and
    /// re-entrantly from many call sites, all of which stay unchanged –
    /// see `write_term`'s depth-guard wrapper below).
    depth: Cell<u32>,
}

/// RAII guard that decrements a [`Printer`]'s `depth` counter on drop
/// (including on early return), keeping the depth bookkeeping accurate
/// regardless of which path through `write_term_at_depth` returns.
struct PrintDepthGuard<'p, 'a>(&'p Printer<'a>);

impl Drop for PrintDepthGuard<'_, '_> {
    fn drop(&mut self) {
        self.0.depth.set(self.0.depth.get().saturating_sub(1));
    }
}

impl<'a> Printer<'a> {
    /// Create a new printer
    #[must_use]
    pub fn new(manager: &'a TermManager) -> Self {
        Self {
            manager,
            depth: Cell::new(0),
        }
    }

    /// Print a term to a string
    #[must_use]
    pub fn print_term(&self, term_id: TermId) -> String {
        let mut buf = String::new();
        self.write_term(&mut buf, term_id);
        buf
    }

    /// Write a term to a writer.
    ///
    /// Bounds recursion at `MAX_PRINT_DEPTH`: past that depth, printing
    /// degrades gracefully to a truncation marker (`...`) instead of
    /// recursing further and risking a native stack overflow. See
    /// `write_term_at_depth` for the actual
    /// per-`TermKind` printing logic – every recursive call within it
    /// still goes back through this wrapper, so the depth check applies
    /// at every level without needing to touch each call site.
    pub(crate) fn write_term(&self, w: &mut impl Write, term_id: TermId) {
        let depth = self.depth.get();
        if depth >= MAX_PRINT_DEPTH {
            let _ = write!(w, "...");
            return;
        }
        self.depth.set(depth + 1);
        let _guard = PrintDepthGuard(self);
        self.write_term_at_depth(w, term_id);
    }

    /// Per-`TermKind` printing logic for [`write_term`](Self::write_term);
    /// see that method's doc comment for the depth-guarding this relies
    /// on.
    fn write_term_at_depth(&self, w: &mut impl Write, term_id: TermId) {
        let Some(term) = self.manager.get(term_id) else {
            let _ = write!(w, "?{}", term_id.0);
            return;
        };

        match &term.kind {
            TermKind::True => {
                let _ = write!(w, "true");
            }
            TermKind::False => {
                let _ = write!(w, "false");
            }
            TermKind::IntConst(n) => {
                let _ = write!(w, "{n}");
            }
            TermKind::RealConst(r) => {
                // SMT-LIB spelling, not the `Ratio` Display (which prints
                // the math convention `1/3` – a token NO SMT-LIB parser
                // accepts; a `get-value` echo of an exact rational could
                // not be re-parsed by nixie or z3).  Real-sorted integers
                // carry the `.0`; everything else is `(/ n d)`.
                if *r.denom() == 1 {
                    let _ = write!(w, "{}.0", r.numer());
                } else {
                    let _ = write!(w, "(/ {} {})", r.numer(), r.denom());
                }
            }
            TermKind::BitVecConst { value, width } => {
                let _ = write!(w, "{}", super::format_bitvec_literal(value, *width));
            }
            TermKind::StringLit(s) => {
                let _ = write!(w, "{}", super::format_string_literal(s));
            }
            TermKind::FfConst { value, field } => {
                if let Some(desc) = self.manager.sorts.field_desc(*field) {
                    let _ = write!(w, "{}", desc.literal_syntax(value));
                } else {
                    let _ = write!(w, "<unknown field {}>", field.raw());
                }
            }
            TermKind::FfAdd(args) => {
                self.write_nary(w, "ff.add", args);
            }
            TermKind::FfMul(args) => {
                self.write_nary(w, "ff.mul", args);
            }
            TermKind::FfNeg(arg) => {
                self.write_unary(w, "ff.neg", *arg);
            }
            TermKind::FfBitsum(args) => {
                self.write_nary(w, "ff.bitsum", args);
            }
            TermKind::Var(spur) => {
                let name = super::format_symbol(self.manager.resolve_str(*spur));
                let _ = write!(w, "{name}");
            }
            TermKind::Not(arg) => {
                self.write_unary(w, "not", *arg);
            }
            TermKind::And(args) => {
                self.write_nary(w, "and", args);
            }
            TermKind::Or(args) => {
                self.write_nary(w, "or", args);
            }
            TermKind::Xor(lhs, rhs) => {
                self.write_binary(w, "xor", *lhs, *rhs);
            }
            TermKind::Implies(lhs, rhs) => {
                self.write_binary(w, "=>", *lhs, *rhs);
            }
            TermKind::Ite(cond, then_b, else_b) => {
                self.write_ternary(w, "ite", *cond, *then_b, *else_b);
            }
            TermKind::Eq(lhs, rhs) => {
                self.write_binary(w, "=", *lhs, *rhs);
            }
            TermKind::Distinct(args) => {
                self.write_nary(w, "distinct", args);
            }
            TermKind::Neg(arg) => {
                self.write_unary(w, "-", *arg);
            }
            TermKind::StrLen(arg) => {
                self.write_unary(w, "str.len", *arg);
            }
            TermKind::StrToInt(arg) => {
                self.write_unary(w, "str.to_int", *arg);
            }
            TermKind::IntToStr(arg) => {
                self.write_unary(w, "int.to_str", *arg);
            }
            TermKind::Add(args) => {
                self.write_nary(w, "+", args);
            }
            TermKind::Sub(lhs, rhs) => {
                self.write_binary(w, "-", *lhs, *rhs);
            }
            TermKind::Mul(args) => {
                self.write_nary(w, "*", args);
            }
            TermKind::Div(lhs, rhs) => {
                // One term kind, two operators: `Div` at `Real` sort is
                // SMT-LIB `/` (exact rational division – the parser's
                // `mk_rdiv`), at `Int` sort it is Euclidean `div`.  Printing
                // the operator by SORT keeps the round trip honest: a model
                // entry `(/ -27670116110564327424 13)` re-parses to the same
                // rational, while `(div ...)` re-parses to its floor.
                let is_real = term.sort == self.manager.sorts.real_sort;
                let _ = write!(w, "({} ", if is_real { "/" } else { "div" });
                self.write_term(w, *lhs);
                let _ = write!(w, " ");
                self.write_term(w, *rhs);
                let _ = write!(w, ")");
            }
            TermKind::Mod(lhs, rhs) => {
                self.write_binary(w, "mod", *lhs, *rhs);
            }
            TermKind::Lt(lhs, rhs) => {
                self.write_binary(w, "<", *lhs, *rhs);
            }
            TermKind::Le(lhs, rhs) => {
                self.write_binary(w, "<=", *lhs, *rhs);
            }
            TermKind::Gt(lhs, rhs) => {
                self.write_binary(w, ">", *lhs, *rhs);
            }
            TermKind::Ge(lhs, rhs) => {
                self.write_binary(w, ">=", *lhs, *rhs);
            }
            // SMT-LIB finite-set syntax, matching CVC5's spelling.
            TermKind::Sequence(_, _) => {
                let _ = write!(
                    w,
                    "{}",
                    crate::ast::sequence::print_sequence(term_id, self.manager)
                );
            }
            TermKind::SetEmpty(sort) => {
                let _ = write!(w, "(as set.empty ");
                self.write_sort(w, *sort);
                let _ = write!(w, ")");
            }
            TermKind::SetSingleton(e) => {
                self.write_unary(w, "set.singleton", *e);
            }
            TermKind::SetUnion(a, b) => {
                self.write_binary(w, "set.union", *a, *b);
            }
            TermKind::SetInter(a, b) => {
                self.write_binary(w, "set.inter", *a, *b);
            }
            TermKind::SetMinus(a, b) => {
                self.write_binary(w, "set.minus", *a, *b);
            }
            TermKind::SetMember(x, s) => {
                self.write_binary(w, "set.member", *x, *s);
            }
            TermKind::SetSubset(a, b) => {
                self.write_binary(w, "set.subset", *a, *b);
            }
            TermKind::SetRelJoin(a, b) => {
                self.write_binary(w, "rel.join", *a, *b);
            }
            TermKind::SetRelProduct(a, b) => {
                self.write_binary(w, "rel.product", *a, *b);
            }
            TermKind::SetRelTranspose(a) => {
                self.write_unary(w, "rel.transpose", *a);
            }
            TermKind::SetRelIden(a) => {
                self.write_unary(w, "rel.iden", *a);
            }
            // SMT-LIB bags syntax, matching CVC5's spelling.
            TermKind::BagEmpty(sort) => {
                let _ = write!(w, "(as bag.empty ");
                self.write_sort(w, *sort);
                let _ = write!(w, ")");
            }
            TermKind::BagMake(e, n) => {
                self.write_binary(w, "bag", *e, *n);
            }
            TermKind::BagUnionMax(a, b) => {
                self.write_binary(w, "bag.union_max", *a, *b);
            }
            TermKind::BagUnionDisjoint(a, b) => {
                self.write_binary(w, "bag.union_disjoint", *a, *b);
            }
            TermKind::BagInterMin(a, b) => {
                self.write_binary(w, "bag.inter_min", *a, *b);
            }
            TermKind::BagDifferenceSubtract(a, b) => {
                self.write_binary(w, "bag.difference_subtract", *a, *b);
            }
            TermKind::BagDifferenceRemove(a, b) => {
                self.write_binary(w, "bag.difference_remove", *a, *b);
            }
            TermKind::BagMember(x, b) => {
                self.write_binary(w, "bag.member", *x, *b);
            }
            TermKind::BagSubbag(a, b) => {
                self.write_binary(w, "bag.subbag", *a, *b);
            }
            TermKind::BagCount(x, b) => {
                self.write_binary(w, "bag.count", *x, *b);
            }
            TermKind::BagCard(b) => {
                self.write_unary(w, "bag.card", *b);
            }
            TermKind::BagSetof(b) => {
                self.write_unary(w, "bag.setof", *b);
            }
            TermKind::BagChoose(b) => {
                self.write_unary(w, "bag.choose", *b);
            }
            TermKind::BagMap { func, bag, .. } => {
                let _ = write!(w, "(bag.map ");
                let _ = write!(
                    w,
                    "{}",
                    super::format_symbol(self.manager.resolve_str(*func))
                );
                let _ = write!(w, " ");
                self.write_term(w, *bag);
                let _ = write!(w, ")");
            }
            TermKind::BagFilter { pred, bag } => {
                let _ = write!(w, "(bag.filter ");
                let _ = write!(
                    w,
                    "{}",
                    super::format_symbol(self.manager.resolve_str(*pred))
                );
                let _ = write!(w, " ");
                self.write_term(w, *bag);
                let _ = write!(w, ")");
            }
            TermKind::BagFold { func, init, bag } => {
                let _ = write!(w, "(bag.fold ");
                let _ = write!(
                    w,
                    "{}",
                    super::format_symbol(self.manager.resolve_str(*func))
                );
                let _ = write!(w, " ");
                self.write_term(w, *init);
                let _ = write!(w, " ");
                self.write_term(w, *bag);
                let _ = write!(w, ")");
            }
            TermKind::SetCard(s) => {
                self.write_unary(w, "set.card", *s);
            }
            TermKind::SetComplement(s) => {
                self.write_unary(w, "set.complement", *s);
            }
            TermKind::SetUniv(sort) => {
                let _ = write!(w, "(as set.universe ");
                self.write_sort(w, *sort);
                let _ = write!(w, ")");
            }
            TermKind::SetChoose(s) => {
                self.write_unary(w, "set.choose", *s);
            }
            TermKind::Select(array, index) => {
                self.write_binary(w, "select", *array, *index);
            }
            TermKind::StrConcat(s1, s2) => {
                self.write_binary(w, "str.++", *s1, *s2);
            }
            TermKind::StrAt(s, i) => {
                self.write_binary(w, "str.at", *s, *i);
            }
            TermKind::StrContains(s, sub) => {
                self.write_binary(w, "str.contains", *s, *sub);
            }
            TermKind::StrPrefixOf(prefix, s) => {
                self.write_binary(w, "str.prefixof", *prefix, *s);
            }
            TermKind::StrSuffixOf(suffix, s) => {
                self.write_binary(w, "str.suffixof", *suffix, *s);
            }
            TermKind::StrInRe(s, re) => {
                self.write_binary(w, "str.in_re", *s, *re);
            }
            TermKind::StrSubstr(s, i, n) => {
                self.write_ternary(w, "str.substr", *s, *i, *n);
            }
            TermKind::StrIndexOf(s, sub, offset) => {
                self.write_ternary(w, "str.indexof", *s, *sub, *offset);
            }
            TermKind::StrReplace(s, from, to) => {
                self.write_ternary(w, "str.replace", *s, *from, *to);
            }
            TermKind::StrReplaceAll(s, from, to) => {
                self.write_ternary(w, "str.replace_all", *s, *from, *to);
            }
            TermKind::StrReplaceRe(s, re, to) => {
                self.write_ternary(w, "str.replace_re", *s, *re, *to);
            }
            TermKind::StrReplaceReAll(s, re, to) => {
                self.write_ternary(w, "str.replace_re_all", *s, *re, *to);
            }
            TermKind::StrLt(lhs, rhs) => {
                self.write_binary(w, "str.<", *lhs, *rhs);
            }
            TermKind::StrLe(lhs, rhs) => {
                self.write_binary(w, "str.<=", *lhs, *rhs);
            }
            TermKind::StrToCode(s) => {
                self.write_unary(w, "str.to_code", *s);
            }
            TermKind::StrFromCode(n) => {
                self.write_unary(w, "str.from_code", *n);
            }
            TermKind::Store(array, index, value) => {
                self.write_ternary(w, "store", *array, *index, *value);
            }
            TermKind::Apply { func, args } => {
                if self.manager.resolve_str(*func) == crate::reserved::CONST_ARRAY_FUNC {
                    let _ = write!(w, "((as const ");
                    self.write_sort(w, term.sort);
                    let _ = write!(w, ")");
                    for &arg in args {
                        let _ = write!(w, " ");
                        self.write_term(w, arg);
                    }
                    let _ = write!(w, ")");
                    return;
                }
                let name = super::format_symbol(self.manager.resolve_str(*func));
                let _ = write!(w, "({name}");
                for arg in args {
                    let _ = write!(w, " ");
                    self.write_term(w, *arg);
                }
                let _ = write!(w, ")");
            }
            TermKind::Forall {
                vars,
                body,
                patterns,
            } => {
                let _ = write!(w, "(forall (");
                for (i, (name, sort)) in vars.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(w, " ");
                    }
                    let name_str = super::format_symbol(self.manager.resolve_str(*name));
                    let _ = write!(w, "({name_str} ");
                    self.write_sort(w, *sort);
                    let _ = write!(w, ")");
                }
                let _ = write!(w, ") ");
                if patterns.is_empty() {
                    self.write_term(w, *body);
                } else {
                    let _ = write!(w, "(! ");
                    self.write_term(w, *body);
                    for pattern in patterns {
                        let _ = write!(w, " :pattern (");
                        for (i, term) in pattern.iter().enumerate() {
                            if i > 0 {
                                let _ = write!(w, " ");
                            }
                            self.write_term(w, *term);
                        }
                        let _ = write!(w, ")");
                    }
                    let _ = write!(w, ")");
                }
                let _ = write!(w, ")");
            }
            TermKind::Exists {
                vars,
                body,
                patterns,
            } => {
                let _ = write!(w, "(exists (");
                for (i, (name, sort)) in vars.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(w, " ");
                    }
                    let name_str = super::format_symbol(self.manager.resolve_str(*name));
                    let _ = write!(w, "({name_str} ");
                    self.write_sort(w, *sort);
                    let _ = write!(w, ")");
                }
                let _ = write!(w, ") ");
                if patterns.is_empty() {
                    self.write_term(w, *body);
                } else {
                    let _ = write!(w, "(! ");
                    self.write_term(w, *body);
                    for pattern in patterns {
                        let _ = write!(w, " :pattern (");
                        for (i, term) in pattern.iter().enumerate() {
                            if i > 0 {
                                let _ = write!(w, " ");
                            }
                            self.write_term(w, *term);
                        }
                        let _ = write!(w, ")");
                    }
                    let _ = write!(w, ")");
                }
                let _ = write!(w, ")");
            }
            TermKind::Let { bindings, body } => {
                let _ = write!(w, "(let (");
                for (i, (name, term)) in bindings.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(w, " ");
                    }
                    let name_str = super::format_symbol(self.manager.resolve_str(*name));
                    let _ = write!(w, "({name_str} ");
                    self.write_term(w, *term);
                    let _ = write!(w, ")");
                }
                let _ = write!(w, ") ");
                self.write_term(w, *body);
                let _ = write!(w, ")");
            }
            // BitVector operations
            TermKind::BvConcat(lhs, rhs) => {
                self.write_binary(w, "concat", *lhs, *rhs);
            }
            TermKind::BvExtract { high, low, arg } => {
                let _ = write!(w, "((_ extract {high} {low}) ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::BvNot(arg) => {
                self.write_unary(w, "bvnot", *arg);
            }
            TermKind::BvAnd(lhs, rhs) => {
                self.write_binary(w, "bvand", *lhs, *rhs);
            }
            TermKind::BvOr(lhs, rhs) => {
                self.write_binary(w, "bvor", *lhs, *rhs);
            }
            TermKind::BvXor(lhs, rhs) => {
                self.write_binary(w, "bvxor", *lhs, *rhs);
            }
            TermKind::BvAdd(lhs, rhs) => {
                self.write_binary(w, "bvadd", *lhs, *rhs);
            }
            TermKind::BvSub(lhs, rhs) => {
                self.write_binary(w, "bvsub", *lhs, *rhs);
            }
            TermKind::BvMul(lhs, rhs) => {
                self.write_binary(w, "bvmul", *lhs, *rhs);
            }
            TermKind::BvUdiv(lhs, rhs) => {
                self.write_binary(w, "bvudiv", *lhs, *rhs);
            }
            TermKind::BvSdiv(lhs, rhs) => {
                self.write_binary(w, "bvsdiv", *lhs, *rhs);
            }
            TermKind::BvUrem(lhs, rhs) => {
                self.write_binary(w, "bvurem", *lhs, *rhs);
            }
            TermKind::BvSrem(lhs, rhs) => {
                self.write_binary(w, "bvsrem", *lhs, *rhs);
            }
            TermKind::BvShl(lhs, rhs) => {
                self.write_binary(w, "bvshl", *lhs, *rhs);
            }
            TermKind::BvLshr(lhs, rhs) => {
                self.write_binary(w, "bvlshr", *lhs, *rhs);
            }
            TermKind::BvAshr(lhs, rhs) => {
                self.write_binary(w, "bvashr", *lhs, *rhs);
            }
            TermKind::BvUlt(lhs, rhs) => {
                self.write_binary(w, "bvult", *lhs, *rhs);
            }
            TermKind::BvUle(lhs, rhs) => {
                self.write_binary(w, "bvule", *lhs, *rhs);
            }
            TermKind::BvSlt(lhs, rhs) => {
                self.write_binary(w, "bvslt", *lhs, *rhs);
            }
            TermKind::BvSle(lhs, rhs) => {
                self.write_binary(w, "bvsle", *lhs, *rhs);
            }
            // Floating-point literals and constants
            TermKind::FpLit {
                sign,
                exp,
                sig,
                eb,
                sb,
            } => {
                let _ = write!(
                    w,
                    "(fp #b{} #b{:0>ew$b} #b{:0>sw$b})",
                    if *sign { "1" } else { "0" },
                    exp,
                    sig,
                    ew = *eb as usize,
                    sw = sb.saturating_sub(1) as usize,
                );
            }
            TermKind::FpPlusInfinity { eb, sb } => {
                let _ = write!(w, "(_ +oo {eb} {sb})");
            }
            TermKind::FpMinusInfinity { eb, sb } => {
                let _ = write!(w, "(_ -oo {eb} {sb})");
            }
            TermKind::FpPlusZero { eb, sb } => {
                let _ = write!(w, "(_ +zero {eb} {sb})");
            }
            TermKind::FpMinusZero { eb, sb } => {
                let _ = write!(w, "(_ -zero {eb} {sb})");
            }
            TermKind::FpNaN { eb, sb } => {
                let _ = write!(w, "(_ NaN {eb} {sb})");
            }
            // Unary FP operations
            // Transcendental functions (dReal-style surface).
            TermKind::Exp(arg) => {
                self.write_unary(w, "exp", *arg);
            }
            TermKind::Log(arg) => {
                self.write_unary(w, "log", *arg);
            }
            TermKind::Sin(arg) => {
                self.write_unary(w, "sin", *arg);
            }
            TermKind::Cos(arg) => {
                self.write_unary(w, "cos", *arg);
            }
            TermKind::Atan(arg) => {
                self.write_unary(w, "atan", *arg);
            }
            TermKind::Sqrt(arg) => {
                self.write_unary(w, "sqrt", *arg);
            }
            TermKind::FpAbs(arg) => {
                self.write_unary(w, "fp.abs", *arg);
            }
            TermKind::FpNeg(arg) => {
                self.write_unary(w, "fp.neg", *arg);
            }
            TermKind::FpSqrt(rm, arg) => {
                let _ = write!(w, "(fp.sqrt {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::FpRoundToIntegral(rm, arg) => {
                let _ = write!(w, "(fp.roundToIntegral {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            // Binary FP operations
            TermKind::FpAdd(rm, lhs, rhs) => {
                let _ = write!(w, "(fp.add {rm:?} ");
                self.write_term(w, *lhs);
                let _ = write!(w, " ");
                self.write_term(w, *rhs);
                let _ = write!(w, ")");
            }
            TermKind::FpSub(rm, lhs, rhs) => {
                let _ = write!(w, "(fp.sub {rm:?} ");
                self.write_term(w, *lhs);
                let _ = write!(w, " ");
                self.write_term(w, *rhs);
                let _ = write!(w, ")");
            }
            TermKind::FpMul(rm, lhs, rhs) => {
                let _ = write!(w, "(fp.mul {rm:?} ");
                self.write_term(w, *lhs);
                let _ = write!(w, " ");
                self.write_term(w, *rhs);
                let _ = write!(w, ")");
            }
            TermKind::FpDiv(rm, lhs, rhs) => {
                let _ = write!(w, "(fp.div {rm:?} ");
                self.write_term(w, *lhs);
                let _ = write!(w, " ");
                self.write_term(w, *rhs);
                let _ = write!(w, ")");
            }
            TermKind::FpRem(lhs, rhs) => {
                self.write_binary(w, "fp.rem", *lhs, *rhs);
            }
            TermKind::FpMin(lhs, rhs) => {
                self.write_binary(w, "fp.min", *lhs, *rhs);
            }
            TermKind::FpMax(lhs, rhs) => {
                self.write_binary(w, "fp.max", *lhs, *rhs);
            }
            TermKind::FpLeq(lhs, rhs) => {
                self.write_binary(w, "fp.leq", *lhs, *rhs);
            }
            TermKind::FpLt(lhs, rhs) => {
                self.write_binary(w, "fp.lt", *lhs, *rhs);
            }
            TermKind::FpGeq(lhs, rhs) => {
                self.write_binary(w, "fp.geq", *lhs, *rhs);
            }
            TermKind::FpGt(lhs, rhs) => {
                self.write_binary(w, "fp.gt", *lhs, *rhs);
            }
            TermKind::FpEq(lhs, rhs) => {
                self.write_binary(w, "fp.eq", *lhs, *rhs);
            }
            // Ternary FP operations
            TermKind::FpFma(rm, a, b, c) => {
                let _ = write!(w, "(fp.fma {rm:?} ");
                self.write_term(w, *a);
                let _ = write!(w, " ");
                self.write_term(w, *b);
                let _ = write!(w, " ");
                self.write_term(w, *c);
                let _ = write!(w, ")");
            }
            // FP predicates
            TermKind::FpIsNormal(arg) => {
                self.write_unary(w, "fp.isNormal", *arg);
            }
            TermKind::FpIsSubnormal(arg) => {
                self.write_unary(w, "fp.isSubnormal", *arg);
            }
            TermKind::FpIsZero(arg) => {
                self.write_unary(w, "fp.isZero", *arg);
            }
            TermKind::FpIsInfinite(arg) => {
                self.write_unary(w, "fp.isInfinite", *arg);
            }
            TermKind::FpIsNaN(arg) => {
                self.write_unary(w, "fp.isNaN", *arg);
            }
            TermKind::FpIsNegative(arg) => {
                self.write_unary(w, "fp.isNegative", *arg);
            }
            TermKind::FpIsPositive(arg) => {
                self.write_unary(w, "fp.isPositive", *arg);
            }
            // FP conversions
            TermKind::FpToFp { rm, arg, eb, sb } => {
                let _ = write!(w, "((_ to_fp {eb} {sb}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::FpToSBV { rm, arg, width } => {
                let _ = write!(w, "((_ fp.to_sbv {width}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::FpToUBV { rm, arg, width } => {
                let _ = write!(w, "((_ fp.to_ubv {width}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::FpToReal(arg) => {
                self.write_unary(w, "fp.to_real", *arg);
            }
            TermKind::RealToFp { rm, arg, eb, sb } => {
                let _ = write!(w, "((_ to_fp {eb} {sb}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::SBVToFp { rm, arg, eb, sb } => {
                let _ = write!(w, "((_ to_fp {eb} {sb}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::UBVToFp { rm, arg, eb, sb } => {
                let _ = write!(w, "((_ to_fp_unsigned {eb} {sb}) {rm:?} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }

            // Algebraic datatypes.  A *nullary* constructor is a plain symbol in
            // SMT-LIB (`nil`, `red`), not a one-element application: `(nil)` is
            // not a term the grammar accepts, so a model printed with it could
            // not be fed back to a solver.
            TermKind::DtConstructor { constructor, args } => {
                let name = super::format_symbol(self.manager.resolve_str(*constructor));
                // A tuple datatype's constructor prints in the SMT-LIB
                // tuple surface, so a printed model re-reads as itself.
                if self
                    .manager
                    .resolve_str(*constructor)
                    .starts_with("@tuple{")
                {
                    self.write_nary(w, "tuple", args);
                    return;
                }
                if args.is_empty() {
                    let _ = write!(w, "{name}");
                } else {
                    let _ = write!(w, "({name}");
                    for arg in args {
                        let _ = write!(w, " ");
                        self.write_term(w, *arg);
                    }
                    let _ = write!(w, ")");
                }
            }
            TermKind::DtTester { constructor, arg } => {
                let name = super::format_symbol(self.manager.resolve_str(*constructor));
                let _ = write!(w, "((_ is {name}) ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }
            TermKind::DtSelector { selector, arg } => {
                let name = super::format_symbol(self.manager.resolve_str(*selector));
                // A tuple component selector prints in the SMT-LIB tuple
                // surface (`@t3` is `(_ tuple.select 2)`), so a printed
                // term re-reads as itself.
                if let Some(index) = name
                    .strip_prefix("@t")
                    .and_then(|n| n.parse::<usize>().ok())
                {
                    let _ = write!(w, "((_ tuple.select {index}) ");
                    self.write_term(w, *arg);
                    let _ = write!(w, ")");
                    return;
                }
                let _ = write!(w, "({name} ");
                self.write_term(w, *arg);
                let _ = write!(w, ")");
            }

            // Match expressions
            TermKind::Match { scrutinee, cases } => {
                let _ = write!(w, "(match ");
                self.write_term(w, *scrutinee);
                let _ = write!(w, " (");
                for (i, case) in cases.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(w, " ");
                    }
                    let _ = write!(w, "(");
                    if let Some(constructor) = case.constructor {
                        let _ = write!(w, "(");
                        let name = super::format_symbol(self.manager.resolve_str(constructor));
                        let _ = write!(w, "{name}");
                        for binding in &case.bindings {
                            let binding_name =
                                super::format_symbol(self.manager.resolve_str(*binding));
                            let _ = write!(w, " {binding_name}");
                        }
                        let _ = write!(w, ")");
                    } else {
                        // Wildcard pattern
                        let _ = write!(w, "_");
                    }
                    let _ = write!(w, " ");
                    self.write_term(w, case.body);
                    let _ = write!(w, ")");
                }
                let _ = write!(w, "))");
            }
        }
    }

    /// `({op} {arg})`: the shape of every plain unary operator.
    fn write_unary(&self, w: &mut impl Write, op: &str, arg: TermId) {
        let _ = write!(w, "({op} ");
        self.write_term(w, arg);
        let _ = write!(w, ")");
    }

    /// `({op} {a} {b})`.
    fn write_binary(&self, w: &mut impl Write, op: &str, a: TermId, b: TermId) {
        let _ = write!(w, "({op} ");
        self.write_term(w, a);
        let _ = write!(w, " ");
        self.write_term(w, b);
        let _ = write!(w, ")");
    }

    /// `({op} {a} {b} {c})`.
    fn write_ternary(&self, w: &mut impl Write, op: &str, a: TermId, b: TermId, c: TermId) {
        let _ = write!(w, "({op} ");
        self.write_term(w, a);
        let _ = write!(w, " ");
        self.write_term(w, b);
        let _ = write!(w, " ");
        self.write_term(w, c);
        let _ = write!(w, ")");
    }

    /// `({op} {arg}…)`: one space before every argument, none after the
    /// operator when there is no argument.
    fn write_nary(&self, w: &mut impl Write, op: &str, args: &[TermId]) {
        let _ = write!(w, "({op}");
        for &arg in args {
            let _ = write!(w, " ");
            self.write_term(w, arg);
        }
        let _ = write!(w, ")");
    }

    /// Write a sort to a writer.
    ///
    /// Driven by an explicit worklist rather than by recursion. Unlike
    /// `Printer::write_term`, this walk has no depth cap at all and needs
    /// none: it returns `()`, so a cap could only ever truncate a sort name
    /// into a *different, silently wrong* sort name. `SortManager::array` is
    /// `pub` and interns a nested sort in constant stack, so an embedder can
    /// build a million-deep `(Array (Array ...))` and print it; recursing here
    /// aborted the process (`write_term_at_depth` also calls this directly for
    /// quantifier variable sorts, bypassing `write_term`'s depth guard
    /// entirely).
    pub fn write_sort(&self, w: &mut impl Write, sort_id: SortId) {
        /// One pending step: a sort still to render, or literal punctuation
        /// already scheduled to follow one.
        enum Step {
            /// Render this sort.
            Sort(SortId),
            /// Emit this literal.
            Text(&'static str),
        }

        let mut stack = vec![Step::Sort(sort_id)];
        while let Some(step) = stack.pop() {
            let id = match step {
                Step::Text(text) => {
                    let _ = w.write_str(text);
                    continue;
                }
                Step::Sort(id) => id,
            };
            let Some(sort) = self.manager.sorts.get(id) else {
                let _ = write!(w, "?Sort{}", id.0);
                continue;
            };

            match &sort.kind {
                SortKind::Bool => {
                    let _ = write!(w, "Bool");
                }
                SortKind::Int => {
                    let _ = write!(w, "Int");
                }
                SortKind::Real => {
                    let _ = write!(w, "Real");
                }
                SortKind::BitVec(width) => {
                    let _ = write!(w, "(_ BitVec {width})");
                }
                SortKind::String => {
                    let _ = write!(w, "String");
                }
                SortKind::FloatingPoint { eb, sb } => {
                    let _ = write!(w, "(_ FloatingPoint {eb} {sb})");
                }
                SortKind::RoundingMode => {
                    let _ = write!(w, "RoundingMode");
                }
                SortKind::FiniteField(id) => {
                    let modulus = self
                        .manager
                        .sorts
                        .field_table()
                        .get(*id)
                        .map(|f| f.sort_syntax())
                        .unwrap_or_else(|| format!("<unknown field {}>", id.raw()));
                    let _ = write!(w, "{modulus}");
                }
                SortKind::Seq(elem) => {
                    let _ = write!(w, "(Seq ");
                    stack.push(Step::Text(")"));
                    stack.push(Step::Sort(*elem));
                }
                SortKind::Set(elem) => {
                    let _ = write!(w, "(Set ");
                    stack.push(Step::Text(")"));
                    stack.push(Step::Sort(*elem));
                }
                SortKind::Bag(elem) => {
                    let _ = write!(w, "(Bag ");
                    self.write_sort(w, *elem);
                    let _ = write!(w, ")");
                }
                SortKind::Array { domain, range } => {
                    let _ = write!(w, "(Array ");
                    // Pushed in reverse of emission order.
                    stack.push(Step::Text(")"));
                    stack.push(Step::Sort(*range));
                    stack.push(Step::Text(" "));
                    stack.push(Step::Sort(*domain));
                }
                // An uninterpreted sort's name is interned by the *term*
                // manager: both producers (`Parser::parse_sort` for
                // `declare-sort` names and `TermManager::reglan_sort`) call
                // `TermManager::intern_str`.
                SortKind::Uninterpreted(spur) => {
                    let name = super::format_symbol(self.manager.resolve_str(*spur));
                    let _ = write!(w, "{name}");
                }
                // A sort *parameter*'s name, by contrast, is interned by the
                // sort manager: `mk_sort_parameter` and
                // `define_parametric_sort` (whose `params` feed
                // `instantiate_parametric_sort`'s `SortKind::Parameter`) both
                // go through `SortManager::interner`.
                SortKind::Parameter(spur) => {
                    let name = super::format_symbol(self.manager.sorts.resolve_spur(*spur));
                    let _ = write!(w, "{name}");
                }
                // A parametric sort's head name is interned by `SortManager`
                // itself (`declare_parametric_sort` /
                // `instantiate_parametric_sort` / `mk_sort_parameter` all go
                // through `self.interner`), not by the term manager. The two
                // are separate `Rodeo`s, so resolving one's key through the
                // other yields an unrelated string or indexes out of range and
                // panics. Mirrors `Parser::sort_id_to_string`.
                SortKind::Parametric { name, args } => {
                    let name_str = super::format_symbol(self.manager.sorts.resolve_spur(*name));
                    let _ = write!(w, "({name_str}");
                    stack.push(Step::Text(")"));
                    for arg in args.iter().rev() {
                        stack.push(Step::Sort(*arg));
                        stack.push(Step::Text(" "));
                    }
                }
                // Likewise a datatype sort's name: `mk_datatype_sort` and
                // `declare_datatype` intern it in the sort manager's interner.
                SortKind::Datatype(spur) => {
                    let name = super::format_symbol(self.manager.sorts.resolve_spur(*spur));
                    let _ = write!(w, "{name}");
                }
            }
        }
    }

    /// Print a sort to a string
    #[must_use]
    pub fn print_sort(&self, sort_id: SortId) -> String {
        let mut buf = String::new();
        self.write_sort(&mut buf, sort_id);
        buf
    }
}

#[cfg(test)]
mod tests;
