//! Soundness guards for the encoder / theory dispatch.
//!
//! Two families of checks split out of `encode.rs` to keep every file under the
//! 2000-line limit:
//!
//!   * the **arithmetic honesty gate** – detect comparison/equality atoms the
//!     linear solver cannot represent (integer `div`/`mod`, nonlinear products,
//!     out-of-range constants), so `check` can answer `Unknown` rather than
//!     trust a free-Boolean encoding; and
//!   * the **depth guard** – a non-recursive scan that reports when a formula
//!     nests deeper than [`ENCODE_DEPTH_LIMIT`](super::ENCODE_DEPTH_LIMIT), used
//!     to bail out before a recursive pass overflows the native stack.

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_traits::ToPrimitive;

use super::Solver;
use super::types::Constraint;

impl Solver {
    /// Honesty gate (soundness): returns `true` when some *active* arithmetic
    /// comparison / equality atom could not be turned into a linear constraint
    /// and therefore carries no theory semantics – `encode` left it as a free
    /// Boolean.  Trusting the SAT layer to pick a truth value for such an atom
    /// produces a spurious `Sat`/`Unsat`, so `check` answers `Unknown` instead.
    ///
    /// Only atoms that genuinely contain a construct the linear solver cannot
    /// represent (integer `div`/`mod`, a nonlinear product, or an out-of-range
    /// constant) are gated; atoms with a valid linear parse, and BV atoms
    /// (handled by the BV solver), are ignored.
    pub(super) fn arith_atoms_need_theory(&self, manager: &TermManager) -> bool {
        // A parse that failed on COEFFICIENT width leaves its atom with no
        // constraint registration at all (the encode bails before
        // `var_to_constraint` is populated), so the loop below cannot see
        // it – the recorded `arith_parse_overflow` reasons are the only
        // witness. Without this check such an atom is a free Boolean the
        // SAT core satisfies at will: observed as a wrong `sat` on
        // `(= v0 (+ (* 9223372036854775808 v1) 1))` (v0 = 0, v1 > 0 is
        // unsatisfiable; the solver answered sat because the wide-
        // coefficient equality vanished). Reasons are recorded only for
        // encoded atoms, so gating on any record is conservative and
        // sound.
        if !self.arith_enc.arith_parse_overflow.is_empty() {
            return true;
        }
        for (var, constraint) in &self.atoms.var_to_constraint {
            let (lhs, rhs) = match constraint {
                Constraint::Lt(l, r)
                | Constraint::Le(l, r)
                | Constraint::Gt(l, r)
                | Constraint::Ge(l, r)
                | Constraint::Eq(l, r) => (*l, *r),
                _ => continue,
            };
            // Only Int/Real atoms are the linear ArithSolver's responsibility.
            let lhs_is_arith = manager.get(lhs).is_some_and(|t| {
                t.sort == manager.sorts.int_sort || t.sort == manager.sorts.real_sort
            });
            if !lhs_is_arith {
                continue;
            }
            // A successful linear parse means the atom's *shape* is handled.  It
            // may still rest on a `div`/`mod`/numeric-`ite` sub-term that the
            // parse accepted as an opaque atom, which only carries meaning once
            // its defining axioms have been asserted (see `arith_axioms`).
            if self.atoms.var_to_parsed_arith.contains_key(var) {
                if self.term_has_undefined_arith_def(lhs, manager)
                    || self.term_has_undefined_arith_def(rhs, manager)
                {
                    return true;
                }
                continue;
            }
            // The parse failed with the constant arithmetic out of range
            // (`arith_parse_overflow`): the atom has no linear constraint at
            // all, and unlike the nonlinear case there is no structural
            // tell in the term (every leaf fits `i64`; only the folded sum
            // does not) – hence the explicit record.  Gate it.
            if let Some(atom) = self.atoms.var_to_term.get(var.index()).copied()
                && self.arith_enc.arith_parse_overflow.contains(&atom)
            {
                return true;
            }
            if self.term_contains_unhandled_arith(lhs, manager)
                || self.term_contains_unhandled_arith(rhs, manager)
            {
                return true;
            }
        }
        false
    }

    /// Returns `true` when some *active* arithmetic atom mentions a
    /// `div` / `mod` / numeric-`ite` term whose defining axioms are missing.
    ///
    /// This is the post-search half of the honesty gate: `check_core`
    /// axiomatises everything reachable from the assertions before solving, but
    /// a lemma produced during the search can internalise a fresh such term, and
    /// a `Sat` built over it would be a guess.
    pub(super) fn arith_defs_incomplete(&self, manager: &TermManager) -> bool {
        for constraint in self.atoms.var_to_constraint.values() {
            let (lhs, rhs) = match constraint {
                Constraint::Lt(l, r)
                | Constraint::Le(l, r)
                | Constraint::Gt(l, r)
                | Constraint::Ge(l, r)
                | Constraint::Eq(l, r) => (*l, *r),
                _ => continue,
            };
            let lhs_is_arith = manager.get(lhs).is_some_and(|t| {
                t.sort == manager.sorts.int_sort || t.sort == manager.sorts.real_sort
            });
            if !lhs_is_arith {
                continue;
            }
            if self.term_has_undefined_arith_def(lhs, manager)
                || self.term_has_undefined_arith_def(rhs, manager)
            {
                return true;
            }
        }
        false
    }

    /// Structural DAG scan for `div` / `mod` / numeric-`ite` sub-terms that have
    /// not received their defining axioms.
    ///
    /// Unlike [`Self::term_contains_unhandled_arith`] this asks *only* about
    /// missing definitions, so it can be applied to atoms whose linear parse
    /// already succeeded without re-litigating nonlinearity or constant range.
    fn term_has_undefined_arith_def(&self, term: TermId, manager: &TermManager) -> bool {
        let mut stack: Vec<TermId> = vec![term];
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            match &node.kind {
                TermKind::Div(a, b) | TermKind::Mod(a, b) => {
                    if !self.arith_enc.axioms.arith_defined_terms.contains(&t) {
                        return true;
                    }
                    stack.push(*a);
                    stack.push(*b);
                }
                TermKind::Ite(_, a, b) => {
                    let numeric =
                        node.sort == manager.sorts.int_sort || node.sort == manager.sorts.real_sort;
                    if numeric {
                        if !self.arith_enc.axioms.arith_defined_terms.contains(&t) {
                            return true;
                        }
                        stack.push(*a);
                        stack.push(*b);
                    }
                }
                TermKind::Add(args) | TermKind::Mul(args) => {
                    for &a in args {
                        stack.push(a);
                    }
                }
                TermKind::Sub(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                TermKind::Neg(a) => stack.push(*a),
                _ => {}
            }
        }
        false
    }

    /// Structural DAG scan (explicit stack, no unbounded recursion) that returns
    /// `true` when `term` contains an arithmetic construct the linear solver
    /// cannot encode: a `div`/`mod`/numeric-`ite` term still missing its
    /// defining axioms, a nonlinear multiplication (two or more variable
    /// factors), or a constant too large for `i64`.
    fn term_contains_unhandled_arith(&self, term: TermId, manager: &TermManager) -> bool {
        let mut stack: Vec<TermId> = vec![term];
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            match &node.kind {
                TermKind::Div(a, b) | TermKind::Mod(a, b) => {
                    if !self.arith_enc.axioms.arith_defined_terms.contains(&t) {
                        return true;
                    }
                    stack.push(*a);
                    stack.push(*b);
                }
                TermKind::Ite(_, a, b) => {
                    let numeric =
                        node.sort == manager.sorts.int_sort || node.sort == manager.sorts.real_sort;
                    if numeric {
                        if !self.arith_enc.axioms.arith_defined_terms.contains(&t) {
                            return true;
                        }
                        stack.push(*a);
                        stack.push(*b);
                    }
                }
                // A too-big `IntConst` is NOT unhandled any more: the linear
                // parser abstracts it to a shared opaque tableau column
                // (exact for refutation, gated on `sat` by
                // `arith_abstracted_big_const`), so it must not veto the
                // whole goal here.  Wide `BitVecConst`s in arithmetic keep
                // their honest reject: the BV theory handles them exactly on
                // its own paths, and this parser cannot.
                TermKind::BitVecConst { value, .. } if value.to_i64().is_none() => return true,
                TermKind::Mul(args) => {
                    let mut variable_factors = 0usize;
                    for &a in args {
                        if Self::arith_subterm_has_variable(a, manager) {
                            variable_factors += 1;
                        }
                        stack.push(a);
                    }
                    if variable_factors >= 2 {
                        return true;
                    }
                }
                TermKind::Add(args) => {
                    for &a in args {
                        stack.push(a);
                    }
                }
                TermKind::Sub(a, b)
                | TermKind::Eq(a, b)
                | TermKind::Lt(a, b)
                | TermKind::Le(a, b)
                | TermKind::Gt(a, b)
                | TermKind::Ge(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                TermKind::Neg(a) | TermKind::Not(a) => stack.push(*a),
                // Transcendental functions are never linear-representable:
                // the linear parser has no row for them, so an atom carrying
                // one is a free Boolean to the SAT core – the honesty gate
                // must answer `unknown` unless the delta-ICP dispatcher
                // (`check_trans`) took the goal.  Without this arm a
                // `(= (exp x) 2.0)` answered a spurious `sat`.
                TermKind::Exp(a)
                | TermKind::Log(a)
                | TermKind::Sin(a)
                | TermKind::Cos(a)
                | TermKind::Atan(a)
                | TermKind::Sqrt(a) => {
                    if !self.arith_enc.trans_dispatch_answered {
                        return true;
                    }
                    stack.push(*a);
                }
                TermKind::Sequence(_, args)
                | TermKind::And(args)
                | TermKind::Or(args)
                | TermKind::Distinct(args) => {
                    for &a in args {
                        stack.push(a);
                    }
                }
                // `let` is transparent – walk into it so a nonlinear product
                // bound by a let is seen (otherwise CDCL returned spurious sat
                // on let/ite-heavy industrial QF_NIA).
                TermKind::Let { bindings, body } => {
                    for &(_, v) in bindings.iter() {
                        stack.push(v);
                    }
                    stack.push(*body);
                }
                _ => {}
            }
        }
        false
    }

    /// Returns `true` if the arithmetic subtree rooted at `term` is not a pure
    /// constant – i.e. it reaches a variable, an uninterpreted application, an
    /// array select, a div/mod node, or a conditional value.  Used to count the
    /// non-constant factors of a product when deciding whether it is nonlinear.
    fn arith_subterm_has_variable(term: TermId, manager: &TermManager) -> bool {
        let mut stack: Vec<TermId> = vec![term];
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            match &node.kind {
                TermKind::Var(_)
                | TermKind::Apply { .. }
                | TermKind::Select(_, _)
                | TermKind::DtSelector { .. }
                | TermKind::Div(_, _)
                | TermKind::Mod(_, _)
                | TermKind::Ite(_, _, _)
                | TermKind::Exp(_)
                | TermKind::Log(_)
                | TermKind::Sin(_)
                | TermKind::Cos(_)
                | TermKind::Atan(_)
                | TermKind::Sqrt(_) => return true,
                TermKind::Add(args) | TermKind::Mul(args) => {
                    for &a in args {
                        stack.push(a);
                    }
                }
                TermKind::Sub(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                TermKind::Neg(a) => stack.push(*a),
                _ => {}
            }
        }
        false
    }

    /// The depth guard's fold-rescue ladder, shared by `assert` and
    /// `assert_named`: rung 1 is the iterative ground-constant fold
    /// (`fold_ground`); rung 2 is the iterative, memoized BOTTOM-UP
    /// simplify (`TermManager::simplify`: explicit heap stack, so it is
    /// depth-safe where `ctx_simplify`'s native mutual recursion is not).
    /// Rung 2 carries the guard-equality elimination – `eq_ite_rules`
    /// fires in `simplify`'s `Eq` arm as well – which collapses the
    /// nec-smt priority-select ite spines the ground fold cannot touch
    /// (a spine that folds to `false` answers `unsat` through the
    /// constant gate; one that folds to any shallow term proceeds
    /// through the normal pipeline instead of being split or refused).
    ///
    /// Returns the rescued (shallow-enough) replacement, or `None` when
    /// the term is still genuinely deep after both rungs (the
    /// honest `Unknown` refusal follows as
    /// before).  Every rewrite here is an unconditional equivalence, so
    /// any replacement preserves the assertion's meaning exactly.
    pub(super) fn deep_fold_rescue(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let folded = nixie_core::rewrite::ground_fold::fold_ground(term, manager);
        if folded != term && !self.term_exceeds_encode_depth(folded, manager) {
            return Some(folded);
        }
        let simplified = manager.simplify(term);
        if simplified != term && !self.term_exceeds_encode_depth(simplified, manager) {
            return Some(simplified);
        }
        None
    }

    /// Returns `true` when the term rooted at `root` nests deeper than
    /// [`ENCODE_DEPTH_LIMIT`](super::ENCODE_DEPTH_LIMIT).
    ///
    /// The check is performed with an explicit work-stack (never native
    /// recursion), so it is itself immune to stack overflow.  It computes the
    /// longest root-to-leaf path over the term DAG, pruning any node already
    /// reached at an equal-or-greater depth so shared sub-terms are not
    /// re-expanded, and returns as soon as the limit is passed.
    pub(super) fn term_exceeds_encode_depth(&self, root: TermId, manager: &TermManager) -> bool {
        // Deepest depth at which each node has already been scheduled.
        //
        // The assertion's POLARITY SKELETON (`and`/`or`/`not`/`=>` chains in
        // the positions `emit_assertion_clauses` flattens with its own
        // explicit worklist) does not consume depth budget here: that walk
        // is iterative, so a 5000-deep left-nested `and` chain (the SAL /
        // Fischer industrial translations) is encoded natively and must not
        // be diverted to `Unknown`.  Only the non-skeleton leaves – the
        // terms the recursive Tseitin encoder and the other native-recursive
        // pre-processing passes actually descend into – are measured against
        // [`ENCODE_DEPTH_LIMIT`](super::ENCODE_DEPTH_LIMIT).
        let mut best: FxHashMap<TermId, u32> = FxHashMap::default();
        let mut seen_skeleton: FxHashSet<(TermId, bool)> = FxHashSet::default();
        let mut skeleton: Vec<(TermId, bool)> = vec![(root, true)];
        while let Some((t, pol)) = skeleton.pop() {
            if !seen_skeleton.insert((t, pol)) {
                continue;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            match &node.kind {
                TermKind::Not(a) => skeleton.push((*a, !pol)),
                TermKind::And(args) if pol => {
                    for &a in args.iter().rev() {
                        skeleton.push((a, true));
                    }
                }
                TermKind::Or(args) if !pol => {
                    for &a in args.iter().rev() {
                        skeleton.push((a, false));
                    }
                }
                // NOTE: `Implies` is deliberately NOT flattened here.
                // `collect_clause_args` does not expand `=>` iteratively
                // either, so an implication chain still reaches the
                // depth-guarded recursive encoder; counting its depth keeps
                // the small-stack contract of `deep_assertion_answers_
                // unknown_on_a_small_stack` (deep ⇒ pre-check ⇒ Unknown,
                // never a deep native recursion).
                _ => {
                    // A non-skeleton leaf: measure its structural depth
                    // (shared-subterm-pruned, early-exit) with the same
                    // scan the old guard used.
                    if Self::subtree_exceeds_encode_depth(t, manager, &mut best) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Depth-limited scan of one non-skeleton subtree (the body of the old
    /// `term_exceeds_encode_depth`).
    ///
    /// The measured depth follows the *native-recursion frontier*, not
    /// total structural depth.  **Bit-vector operation nodes are depth
    /// terminals**: the Tseitin encoder mint-a-var-and-stops on them (only
    /// Bool connectives recurse – see `encode_depth_uncached`), and their
    /// subtrees are consumed by the *iterative* circuit builders
    /// (`encode_bv_term_recursive`, `assert_formula_true`, the unified
    /// link pass), so a 2500-deep `bvadd`/`bvshl`/extract chain costs no
    /// recursion budget anywhere.  Counting it anyway made every deep
    /// bit-vector expression trip the guard – SAGE-style reference chains
    /// (`sage/app7/bench_4443`, depth 2481), `bmc-bv/ex49` (1009), wide
    /// `smulov`/`umulov` overflow checks – and a measured 51 corpus files
    /// answered an instant, spurious `Unknown` at assert time.
    ///
    /// Every other kind keeps the full structural accounting: datatype
    /// constructor/tester/selector chains (the datatype passes recurse –
    /// pinned by `depth_guard_measures_datatype_constructor_chains`),
    /// `match`, `let`, string/FP/arith/array structure (conservative: the
    /// guard protects every walk between assert and verdict, and only the
    /// bit-vector op set has been verified mint-and-stop end to end).
    fn subtree_exceeds_encode_depth(
        root: TermId,
        manager: &TermManager,
        best: &mut FxHashMap<TermId, u32>,
    ) -> bool {
        let limit = super::encode_depth_limit();
        let mut stack: Vec<(TermId, u32)> = vec![(root, 1)];
        while let Some((t, depth)) = stack.pop() {
            if depth > limit {
                return true;
            }
            match best.get(&t) {
                Some(&prev) if prev >= depth => continue,
                _ => {}
            }
            best.insert(t, depth);
            // Bit-vector operation node – and a *bit-vector-sorted*
            // `ite` (the multiplexer chains of the LLBMC-style bmc
            // encodings, a thousand deep): iterative territory, no
            // recursion budget below it.  A Bool-sorted `ite` stays
            // measured (the Tseitin encoder recurses through those);
            // by typing a bit-vector `ite` only ever reaches the Bool
            // encoder under a comparison atom, which mint-a-var-and-stops.
            if manager.get(t).is_some_and(|node| {
                Self::is_bv_operation(&node.kind)
                    || (matches!(node.kind, TermKind::Ite(_, _, _))
                        && manager.sorts.get(node.sort).is_some_and(|s| s.is_bitvec()))
            }) {
                continue;
            }
            Self::push_child_terms(t, manager, depth + 1, &mut stack);
        }
        false
    }

    /// Whether `kind` is a bit-vector *operation* node – the set the
    /// Tseitin encoder mint-a-var-and-stops on and the iterative BV
    /// circuit builders own.  Bit-vector *comparisons* are deliberately
    /// absent: they are Bool-sorted atoms the encoder also stops at, but
    /// descending one level is free and keeps this set minimal.
    fn is_bv_operation(kind: &TermKind) -> bool {
        matches!(
            kind,
            TermKind::BitVecConst { .. }
                | TermKind::BvAdd(_, _)
                | TermKind::BvSub(_, _)
                | TermKind::BvMul(_, _)
                | TermKind::BvNot(_)
                | TermKind::BvAnd(_, _)
                | TermKind::BvOr(_, _)
                | TermKind::BvXor(_, _)
                | TermKind::BvShl(_, _)
                | TermKind::BvLshr(_, _)
                | TermKind::BvAshr(_, _)
                | TermKind::BvConcat(_, _)
                | TermKind::BvExtract { .. }
                | TermKind::BvUdiv(_, _)
                | TermKind::BvSdiv(_, _)
                | TermKind::BvUrem(_, _)
                | TermKind::BvSrem(_, _)
        )
    }

    /// Push every direct sub-term of `term` onto `stack` paired with
    /// `child_depth`.
    ///
    /// The match is exhaustive over every `TermKind` variant – child-carrying
    /// kinds push their children, genuine leaves are listed in a final no-op
    /// arm – so a future variant is a compile error here rather than a
    /// silently unmeasured family.  This scan is what makes
    /// [`Solver::term_exceeds_encode_depth`]'s answer trustworthy: a kind it
    /// skips is a kind through which an over-deep term can pass the guard and
    /// reach the native-recursive passes the guard exists to protect.
    fn push_child_terms(
        term: TermId,
        manager: &TermManager,
        child_depth: u32,
        stack: &mut Vec<(TermId, u32)>,
    ) {
        let Some(node) = manager.get(term) else {
            return;
        };
        node.kind
            .for_each_child(|child| stack.push((child, child_depth)));
    }
}

#[cfg(test)]
mod dsplit_probe_tests;
