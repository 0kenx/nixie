//! Floating-point constant folding through EUF class pins: the lemma
//! driver.
//!
//! The pass's pure half – the value of an `fp` literal, the shape and
//! evaluation of an `fp.*` operator on constants, the exact
//! rational↔floating-point conversions – is `nixie_theories::fp::fold`
//! (issue #61: a theory's folding lives with the theory). What stays here
//! is orchestration: walking the assertions, resolving each operand to a
//! pin through the e-graph and the SAT assignment, and asserting the
//! folded identity into the core as a guarded ground lemma. The other
//! solver modules reach the pure half through this module's re-exports.
//!
//! The FP theory's *defining* lemma family: for every ground `fp.*`
//! application whose operands' equivalence classes are pinned to concrete
//! literals, the operation's value is a bit-exact function of those literals,
//! computable once by the [`Ieee754Engine`].  The pass emits each fold as a
//! **guarded ground clause**
//!
//! ```text
//! (a = lit1) ∧ (b = lit2) → (fp.op(rm, a, b) = fold(lit1, lit2))
//!
//! (a = lit1) ∧ (b = lit2) → fp.pred(rm, a, b)          when it evaluates true
//! ```
//!
//! which is an *unconditionally valid* theory lemma – it is the operation's
//! defining property at concrete operands – so the pass's soundness never
//! depends on the e-graph state that guided the choice of fold; the EUF pins
//! only decide *which* lemmas are worth emitting.  The guard of an operand is
//! always the single atom `(operand = literal)`, never the transitive
//! justification of the pin, which keeps every clause valid independently of
//! how the pin was found.
//!
//! Together with the bit-pattern value marks on FP literals (see
//! [`nixie_theories::euf::EufSolver::declare_fp_const`], wired into the
//! constant-interning leaf path) this closes the unsat direction that the
//! pattern conflict checks and the concrete model builder leave open:
//!
//! ```text
//! x = c1 ∧ y = (fp.add RNE x x) ∧ y = c2        with fold(c1, c1) ≠ c2
//! ```
//!
//! refutes by unit propagation alone: the fold clause forces
//! `fp.add = fold(c1, c1)`, the asserted equalities merge `y` with both the
//! folded literal and `c2`, and the two distinct bit patterns collide in one
//! e-graph class (a distinguished-value conflict).
//!
//! Evaluation is exact and total on the folded shapes – the engine is the
//! same bit-exact core the concrete model builder trusts – and any operand
//! that cannot be resolved to a literal (free variable, a `to_fp` from a
//! Real, a subnormal field wider than 64 bits, …) simply leaves the operation
//! unfolded: no fold, no clause, no verdict risk.  Chains
//! (`z = (fp.mul y y)` where `y = (fp.add x x)`) iterate to a fixpoint inside
//! the pass: a folded operation pins its term (and every EUF-equal alias of
//! it) with the folded value, so downstream operations fold against it.
//!
//! All quantities are capped ([`MAX_FP_FOLD_OPS`]); a cap tripping defers the
//! remaining folds to the next `check` – it never fabricates a partial fold.
//! `fp.roundToIntegral` is not folded (the engine has no exact
//! implementation); those operations stay with the pattern checks and the
//! model builder.

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_theories::FpValue;
use num_bigint::BigInt;
use smallvec::SmallVec;

use super::Solver;
use nixie_theories::fp::fold::{
    FpOpShape, FpValueOrBool, build_fold_lemma, fp_op_shape, mint_fp_lit, rat64,
};
// The pure half of this pass lives in `nixie-theories` (`fp::fold`); these
// are the parts the other solver modules reach through this module's name.
pub(super) use nixie_theories::fp::fold::{
    bv_term_rational, eval_rational, fp_const_key, fp_const_value, fp_value_rational,
    fp_value_rounded_to_integer, rational_to_fp, real_term_arith_clean,
};
use nixie_theories::fp::ieee754_full::Ieee754Engine;

/// Cap on distinct operations folded per pass.  A cap trip defers the
/// remaining folds to the next `check`; it never half-folds an operation.
const MAX_FP_FOLD_OPS: usize = 512;

/// One resolved pin: an exact value, the literal term that carries it (the
/// guard atoms' right-hand side), and the guard atoms that force the pinned
/// term to that value in the theory.
#[derive(Clone)]
struct FpPin {
    value: FpValue,
    witness: TermId,
    guards: Vec<TermId>,
}

impl Solver {
    /// One round of FP constant folding (see the module doc).  Runs in the
    /// early `check_core` phase alongside the other theory-lemma
    /// instantiation passes; the clauses it asserts join the problem the
    /// upcoming search solves.  Nothing here can change a verdict unsoundly:
    /// every emitted clause is a valid theory implication.
    pub(super) fn instantiate_fp_folds(&mut self, manager: &mut TermManager) -> bool {
        // ======== collect the ground fp operations of the assertions ========
        // Iterative walk of the hash-consed DAG (the explicit-stack rule for
        // user-controlled nesting depth).  Quantifier bodies stay opaque:
        // their fp operations are not ground, and a lemma about a bound
        // variable's sub-terms belongs to the instantiation machinery, not
        // to this pass.
        let mut ops: Vec<TermId> = Vec::new();
        {
            let mut visited: FxHashSet<TermId> = FxHashSet::default();
            let mut stack: Vec<TermId> = self.asserted.assertions.clone();
            while let Some(term) = stack.pop() {
                if !visited.insert(term) {
                    continue;
                }
                let Some(td) = manager.get(term) else {
                    continue;
                };
                if matches!(td.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                    continue;
                }
                if fp_op_shape(&td.kind).is_some() {
                    ops.push(term);
                }
                super::term_walk::collect_structural_children(&td.kind, &mut stack);
            }
        }
        if ops.is_empty() {
            return false;
        }

        // ======== resolve operands and fold, iterating to a fixpoint ========
        // Pins come from three sources, in order: the *definitional*
        // assertions of this scope – `(= t lit)` conjuncts at positive
        // polarity, and `(= t op)` conjuncts whose op folds later in this
        // pass – a fold already recorded here, or (on re-checks after a
        // search has run) the e-graph class of the operand.  The first
        // source is what makes the pass work at `check_core` *entry*: the
        // early instantiation phase runs before any propagation, so the
        // level-0 units have not yet reached the e-graph as merges.  The
        // guard atoms keep the whole family valid regardless of source.
        let mut added_any = false;
        let mut engine = Ieee754Engine::new();
        let mut pinned: FxHashMap<TermId, FpPin> = FxHashMap::default();
        // Folded operations only – NOT `pinned.contains_key`: the define pass
        // legitimately pins an OPERATION term contextually (`(= y op)` with
        // `y` pinned equates them under the assertions), and that contextual
        // pin must not suppress folding the operation to its true value (the
        // fold's pin write then overwrites it).
        let mut folded: FxHashSet<TermId> = FxHashSet::default();
        let mut folded_ops = 0usize;
        loop {
            let mut progress = self.fp_define_pass(&mut pinned, manager);
            for &op in &ops {
                if folded.contains(&op) || folded_ops >= MAX_FP_FOLD_OPS {
                    continue;
                }
                // `None` = not foldable (skip); otherwise `(pin, added)`:
                // `pin` is the folded value to record for chains (`None`
                // for predicates), `added` whether a fresh clause reached
                // the SAT core.
                let Some((pin, added)) = self.fold_one(op, &mut engine, &pinned, manager) else {
                    continue;
                };
                progress = true;
                folded_ops += 1;
                folded.insert(op);
                // `added` is false when this check re-derived an
                // already-emitted (and still live) lemma; the fold
                // structure exists either way, so the fall-through signal
                // tracks FIRED, not merely ADDED.
                added_any = true;
                let _ = added;
                if let Some(pin) = pin {
                    pinned.insert(op, pin);
                }
            }
            if !progress || folded_ops >= MAX_FP_FOLD_OPS {
                break;
            }
        }
        added_any
    }

    /// Pin `(= term literal)` conjuncts of the assertion set: an equality
    /// reached at positive polarity whose one side decodes to an FP literal
    /// (or is already pinned) pins the other side.  Iterated by the caller's
    /// fixpoint loop, so an equality to an operation pins that side as soon
    /// as the operation folds.  Returns whether any new pin was made.
    fn fp_define_pass(
        &self,
        pinned: &mut FxHashMap<TermId, FpPin>,
        manager: &mut TermManager,
    ) -> bool {
        let mut progress = false;
        // Positive-polarity walk to equality leaves (iterative; `and`-spines
        // of an assertion are conjuncts, everything else – `or`, `ite`, `not`
        // – carries no definitional fact).
        let mut stack: Vec<TermId> = self.asserted.assertions.clone();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            // Extract the structural step as owned ids so the immutable
            // term-data borrow ends before `fp_pin_of` takes `&mut` the
            // manager (it mints guard atoms).
            let step: Option<(TermId, TermId)> = {
                let Some(td) = manager.get(term) else {
                    continue;
                };
                match &td.kind {
                    TermKind::And(args) => {
                        stack.extend(args.iter().copied());
                        None
                    }
                    TermKind::Eq(l, r) => Some((*l, *r)),
                    _ => None,
                }
            };
            if let Some((l, r)) = step {
                {
                    // Pin each side from the other: a literal or already-
                    // pinned side transfers its value, adding the linking
                    // equality to the guard set (the pin then holds *in the
                    // theory* under `{that equality} ∪ {the source's
                    // guards}`, so downstream clauses stay valid standalone).
                    if !pinned.contains_key(&l)
                        && let Some(pin) = self.fp_pin_of(r, pinned, manager)
                    {
                        let mut guards = pin.guards;
                        guards.push(term);
                        pinned.insert(l, FpPin { guards, ..pin });
                        progress = true;
                    }
                    if !pinned.contains_key(&r)
                        && let Some(pin) = self.fp_pin_of(l, pinned, manager)
                    {
                        let mut guards = pin.guards;
                        guards.push(term);
                        pinned.insert(r, FpPin { guards, ..pin });
                        progress = true;
                    }
                }
            }
        }
        progress
    }

    /// The pin a term denotes right now (see [`Self::resolve_fp_operand`]).
    fn fp_pin_of(
        &self,
        term: TermId,
        pinned: &FxHashMap<TermId, FpPin>,
        manager: &mut TermManager,
    ) -> Option<FpPin> {
        self.resolve_fp_operand(term, pinned, manager)
    }

    /// Fold `op` under the current pins, emitting its guarded lemma when the
    /// operation and all its operands are foldable.  Returns the folded value
    /// for value-producing operations (to pin for downstream folds) or
    /// `None` for predicate folds (nothing to pin).
    fn fold_one(
        &mut self,
        op: TermId,
        engine: &mut Ieee754Engine,
        pinned: &FxHashMap<TermId, FpPin>,
        manager: &mut TermManager,
    ) -> Option<(Option<FpPin>, bool)> {
        let mut added_any = false;
        let shape = {
            let td = manager.get(op)?;
            fp_op_shape(&td.kind)?
        };
        // FP → bit-vector: round the pinned operand's exact value to the
        // INTEGER grid under `rm` and encode at the target width.  The
        // SMT-LIB semantics are UNDERSPECIFIED when the rounded value does
        // not fit the width (z3: any probe satisfiable) – out-of-range,
        // NaN and infinity operands DECLINE, leaving the conversion's atom
        // free, which is exactly that semantics.
        if let FpOpShape::ToBv(rm, width, arg, signed) = shape {
            let pin = self.resolve_fp_operand(arg, pinned, manager)?;
            let cell = fp_value_rounded_to_integer(&pin.value, rm)?;
            let fits = if signed {
                let lo = -(BigInt::from(1) << (width - 1));
                let hi = BigInt::from(1) << (width - 1);
                cell >= lo && cell < hi
            } else {
                cell >= BigInt::from(0) && cell < (BigInt::from(1) << width)
            };
            if !fits {
                return None;
            };
            let encoded = if cell.sign() == num_bigint::Sign::Minus {
                cell.clone() + (BigInt::from(1) << width)
            } else {
                cell.clone()
            };
            let lit = manager.mk_bitvec(encoded, width);
            let guards = pin.guards.clone();
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp.fp_fold_lemmas.insert(lemma);
            if added {
                self.scopes
                    .trail
                    .push(super::trail::TrailOp::FpFoldLemmaAdded { term: lemma });
                self.assert_ground_lemma(lemma, manager);
            }
            // No value pin: the result is bit-vector-sorted, outside the
            // FP pin domain.
            return Some((None, added));
        }
        // A bit-vector conversion folds on the operand's exact integer
        // value: a literal operand is its own witness (unit clause); a
        // variable operand resolves through its e-graph class's
        // distinguished BV constant, guarded by `(operand = witness)` – a
        // bit-vector atom, arithmetically inert (no `div`/`mod` hazard like
        // the real path).
        if let FpOpShape::FromBv(rm, eb, sb, arg, signed) = shape {
            let (rational, witness) = if let Some(r) = bv_term_rational(arg, signed, manager) {
                (r, arg)
            } else if let Some(w) = self.bv_pin_witness(arg, manager)
                && let Some(r) = bv_term_rational(w, signed, manager)
            {
                (r, w)
            } else {
                return None;
            };
            let value = rational_to_fp(&rational, eb, sb, rm)?;
            let guards = if witness == arg {
                Vec::new()
            } else {
                vec![manager.mk_eq(arg, witness)]
            };
            let lit = mint_fp_lit(&value, manager);
            self.euf.declare_fp_const(lit, fp_const_key(&value));
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp.fp_fold_lemmas.insert(lemma);
            if added {
                self.scopes
                    .trail
                    .push(super::trail::TrailOp::FpFoldLemmaAdded { term: lemma });
                self.assert_ground_lemma(lemma, manager);
            }
            return Some((
                Some(FpPin {
                    value,
                    witness: lit,
                    guards,
                }),
                added,
            ));
        }
        // `RealToFp` folds on the operand's exact RATIONAL value – the FP
        // pin machinery never sees its (Real-sorted) operand.  The guard is
        // the atom `(operand = literal-of-value)` when the operand is a
        // compound expression (a literal operand is its own witness).
        if let FpOpShape::FromReal(rm, eb, sb, arg) = shape {
            let rational = eval_rational(arg, manager)?;
            let value = rational_to_fp(&rational, eb, sb, rm)?;
            let mut guards: Vec<TermId> = Vec::new();
            let is_literal = manager.get(arg).is_some_and(|td| {
                matches!(td.kind, TermKind::IntConst(_) | TermKind::RealConst(_))
            });
            if !is_literal {
                let Some(r64) = rat64(&rational) else {
                    // Compound operand whose value cannot be spelled as a
                    // `Rational64` literal: no valid guard atom exists, and
                    // a guardless clause would be conditional on nothing –
                    // skip (the model builder still decides the sat side
                    // exactly).
                    return None;
                };
                if !real_term_arith_clean(arg, manager) {
                    // The guard atom `(operand = literal)` would mention a
                    // `div`/`mod`/numeric-`ite` sub-term, and those carry
                    // defining axioms only in integer mode (real-mode `/`
                    // is deliberately axiom-less – see
                    // `instantiate_arith_axioms`); an axiom-bearing-less
                    // atom trips `arith_defs_incomplete` and downgrades the
                    // whole verdict to `Unknown`.  Skip the fold; the sat
                    // side stays with the model builder's exact path.
                    return None;
                }
                let lit_real = manager.mk_real(r64);
                guards.push(manager.mk_eq(arg, lit_real));
            }
            let lit = mint_fp_lit(&value, manager);
            self.euf.declare_fp_const(lit, fp_const_key(&value));
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp.fp_fold_lemmas.insert(lemma);
            if added {
                self.scopes
                    .trail
                    .push(super::trail::TrailOp::FpFoldLemmaAdded { term: lemma });
                self.assert_ground_lemma(lemma, manager);
            }
            return Some((
                Some(FpPin {
                    value,
                    witness: lit,
                    guards,
                }),
                added,
            ));
        }
        // Resolve every operand to a concrete pin; the fold's guard set is
        // the union of the operands' justification atoms (deduplicated,
        // order-stable).  Literal operands contribute none.
        let mut values: SmallVec<[FpValue; 3]> = SmallVec::new();
        let mut guard_atoms: Vec<TermId> = Vec::new();
        for operand in shape.operands() {
            let pin = self.resolve_fp_operand(operand, pinned, manager)?;
            values.push(pin.value);
            for g in pin.guards {
                if !guard_atoms.contains(&g) {
                    guard_atoms.push(g);
                }
            }
        }
        // Exact evaluation at the concrete operands.
        let result = shape.evaluate(engine, &values);
        // The fold's own pin: value, its minted literal term, and the guard
        // set that justifies it (for downstream folds and define pins).
        let fold_pin = match result {
            FpValueOrBool::Value(value) => {
                let lit = mint_fp_lit(&value, manager);
                self.euf.declare_fp_const(lit, fp_const_key(&value));
                Some(FpPin {
                    value,
                    witness: lit,
                    guards: guard_atoms.clone(),
                })
            }
            FpValueOrBool::Bool(_) => None,
        };
        // Build the lemma: ¬g1 ∨ … ∨ ¬gk ∨ conclusion.
        let lemma = match result {
            FpValueOrBool::Value(_) => {
                let conclusion = manager.mk_eq(op, fold_pin.as_ref().map_or(op, |p| p.witness));
                build_fold_lemma(&guard_atoms, conclusion, manager)
            }
            FpValueOrBool::Bool(b) => {
                let conclusion = if b { op } else { manager.mk_not(op) };
                build_fold_lemma(&guard_atoms, conclusion, manager)
            }
        };
        if self.fp.fp_fold_lemmas.insert(lemma) {
            added_any = true;
            // Journal the dedup entry so `pop` retracts it in lockstep with
            // the clause the SAT scope drops – a later scope re-emits the
            // (still valid) lemma if the shape is still there.
            self.scopes
                .trail
                .push(super::trail::TrailOp::FpFoldLemmaAdded { term: lemma });
            self.assert_ground_lemma(lemma, manager);
        }
        let _ = shape;
        Some((fold_pin, added_any))
    }

    /// Resolve `term` to a concrete pin: its exact value, the literal TERM
    /// that carries it (the guard atom's right-hand side), and the guard
    /// atoms that jointly force `term` to that value *in the theory* – so a
    /// downstream clause built from them is valid on its own, never leaning
    /// on another fold clause being present.
    ///
    /// Sources, in order: the term is itself a literal (no guards); a pin
    /// recorded in this pass (directly, or through an EUF-equal alias –
    /// `(= y (fp.add …))` puts `y` in the folded operation's class); or the
    /// distinguished FP constant of its e-graph class.  `None` = unpinned.
    fn resolve_fp_operand(
        &self,
        term: TermId,
        pinned: &FxHashMap<TermId, FpPin>,
        manager: &mut TermManager,
    ) -> Option<FpPin> {
        // A literal operand: its own witness, no guards.
        if let Some(value) = fp_const_value(term, manager) {
            return Some(FpPin {
                value,
                witness: term,
                guards: Vec::new(),
            });
        }
        if let Some(pin) = pinned.get(&term) {
            return Some(pin.clone());
        }
        // A pinned operation's EUF-equal alias resolves through the direct
        // pin (guard set unchanged – the link `(= alias op)` reaches the
        // pins through the define pass, which adds it explicitly).
        if !pinned.is_empty()
            && let Some(node) = self.euf.term_to_node(term)
        {
            for (other, pin) in pinned {
                if let Some(other_node) = self.euf.term_to_node(*other)
                    && self.euf.are_equal_immutable(other_node, node)
                {
                    return Some(pin.clone());
                }
            }
        }
        // The class's distinguished FP constant, if any.  A class pinned to
        // an Int/Bool/BV constant carries that term as its witness;
        // `fp_const_value` filters it (an FP-sorted operand's class can only
        // carry an FP constant or none).
        let witness = self.euf.class_const_witness(term)?;
        let value = fp_const_value(witness, manager)?;
        Some(FpPin {
            value,
            witness,
            guards: vec![manager.mk_eq(term, witness)],
        })
    }
}

impl Solver {
    /// The `BitVecConst` term a bit-vector operand is pinned to: its
    /// e-graph class's distinguished BV constant (on re-checks, after a
    /// search has merged the assertions), or – at `check_core` entry,
    /// before any propagation – a definitional `(= operand const)` conjunct
    /// of the assertions at positive polarity.
    fn bv_pin_witness(&self, term: TermId, manager: &TermManager) -> Option<TermId> {
        if let Some(w) = self.euf.class_const_witness(term) {
            return Some(w);
        }
        let is_bv_const = |t: TermId| {
            manager
                .get(t)
                .is_some_and(|d| matches!(d.kind, TermKind::BitVecConst { .. }))
        };
        let mut stack: Vec<TermId> = self.asserted.assertions.clone();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            let Some(td) = manager.get(t) else {
                continue;
            };
            match &td.kind {
                TermKind::And(args) => stack.extend(args.iter().copied()),
                TermKind::Eq(l, r) => {
                    if *l == term && is_bv_const(*r) {
                        return Some(*r);
                    }
                    if *r == term && is_bv_const(*l) {
                        return Some(*l);
                    }
                }
                _ => {}
            }
        }
        None
    }
}
