//! Sorting-network **order encoding** of large `distinct` over BitVec.
//!
//! The pairwise encoding of `distinct(a_1..a_n)` mints C(n,2) disequality
//! atoms; at large n that quadratic atom set is the bottleneck the
//! BV-circuit unification campaign measured
//! (`agent/memory/studies/2026-09-distinct-theory-owned-sorts.md`, Attack 3).  The
//! order encoding instead *sorts* the arguments with a Batcher bitonic
//! network of `bvule`-comparators (O(n log² n) comparators, zero
//! disequality atoms) and constrains the sorted outputs to be strictly
//! increasing:
//!
//! ```text
//! result  <=>  s_1 <u s_2 <u … <u s_N
//! ```
//!
//! `distinct` holds exactly when the values admit a strictly increasing
//! arrangement, and a sorting network makes the arrangement *operational*:
//! comparators propagate mid-descent (in the unified main-core architecture
//! – see `bv_unified` in `nixie-solver` – every comparator is a clause the
//! CDCL search can use per decision, which is the property whose absence
//! made this encoding a wash in the embedded-instance era).
//!
//! # Soundness shape (why this is a *definition* plus an asserted unit)
//!
//! The network sorts `n2 = next_power_of_two(n)` wires: the arguments plus
//! `n2 − n` **pad** wires (free bit-vectors; the pigeonhole short-circuit
//! upstream guarantees `n <= 2^w`, hence `n2 <= 2^w`, so a strictly
//! increasing arrangement of all `n2` wires always exists when the
//! arguments are distinct).  With free pads, `result <=> strict-chain` is
//! *not* pointwise equal to `distinct` – a colliding pad can falsify the
//! chain while the arguments stay distinct – so the encoding would be
//! unsound for a negated `distinct` left to float.  The solver-side caller
//! therefore records a spec **only where the assertion spine asserts the
//! term as a unit** (`emit_assertion_clauses`'s fact position): with
//! `result` pinned true, the definition degenerates to the chain, every
//! other occurrence of the term reads `true`, and the model the search
//! returns has all wires distinct – which is exactly the semantics of the
//! asserted `distinct`.  Satisfiability is preserved in both directions:
//! distinct arguments admit good pads (`sat`), and any duplicate argument
//! forces an adjacent equality in the sorted sequence (`unsat`).
//!
//! # Totality whitelist
//!
//! The chain's completeness direction needs `bvult` to be a **total** order
//! over the sort; the builder is therefore only wired up for `BitVec`
//! (the handover's whitelist; `fp.lt`'s NaN incomparability is the live
//! counterexample).
//!
//! # Identity phase guidance
//!
//! The **identity arrangement** – input wire `i` carries the value `i` – is
//! already sorted, so it satisfies every comparator, the strict chain, and
//! the result. When some wires are pinned, reserve their values and give
//! the free wires distinct unused values. The builder *evaluates* the network under
//! that arrangement with the SAT solver's own unit propagation
//! ([`nixie_sat::Solver::assign_and_propagate_level0`]) and records every
//! derived value as a deterministic decision phase.  A descent that follows
//! the phases therefore walks a satisfying assignment; propagation does the
//! rest.  Phases constrain nothing – they only make the satisfying region
//! the first place the search looks.  (Hinting the gate variables by hand
//! instead – "comparators pass through", "control false" – pins a non-model
//! for the descending half-cleaners, whose swaps route through the mux
//! *arms*; the guided descent then thrashes: measured 43k decisions at
//! n=9 where propagation-derived phases need ~2k.)
//!
//! # Correctness proof of the network
//!
//! The 0-1 principle: a comparator network sorts all inputs iff it sorts
//! all 0/1 inputs.  The unit tests below exhaustively verify the generated
//! encoding (network *and* chain, through a real SAT solve) on every 0/1
//! assignment for small n, and randomly for wider inputs.

use super::*;
use nixie_core::ast::{TermKind, TermManager};

/// One network wire: its bits, LSB first.  Intermediate comparator outputs
/// never need a `TermId` – the builder works over raw bit vectors of the
/// active build target.
type Wire = SmallVec<[Var; 32]>;

/// Estimated-clause cap for one network (comparators dominate: ~12 clauses
/// per bit plus the `bvult` ripple; the chain adds ~4 clauses per bit per
/// gap).  A network over this estimate is refused (nothing built) – the
/// caller falls back – because the clause arena cost outruns any search
/// benefit at that shape.
const NETWORK_CLAUSE_CAP: u64 = 50_000_000;

impl BvSolver {
    /// Build the bitonic order-encoding network over `inputs` (arguments
    /// first, pads last; every wire `width` bits) and define `out` as
    /// `strictly increasing over the sorted outputs`.
    ///
    /// Must run inside the build target that owns `out` and the input bits
    /// (the caller's `build_with` window, or the embedded instance in unit
    /// tests).  Returns `false` – building nothing – when the wires have
    /// mismatched widths or the estimated circuit exceeds the size cap
    /// (see the `NETWORK_CLAUSE_CAP` constant).
    pub fn encode_distinct_order_network(&mut self, out: Var, inputs: &[Wire]) -> bool {
        let n2 = inputs.len();
        if n2 < 2 || !n2.is_power_of_two() {
            return false;
        }
        let width = inputs[0].len();
        if width == 0 || inputs.iter().any(|w| w.len() != width) {
            return false;
        }
        let log = n2.trailing_zeros() as u64;
        let comparators = (n2 as u64 / 2).saturating_mul(log.saturating_mul(log));
        let estimated = comparators
            .saturating_mul(width as u64 * 12 + 4)
            .saturating_add(n2 as u64 * width as u64 * 4);
        if estimated > NETWORK_CLAUSE_CAP {
            return false;
        }
        // The phase-guidance pass below creates no clauses, but its
        // evaluation only exists when the identity arrangement fits the
        // domain (n2 <= 2^width); past 63 bits the check itself would
        // overflow, and any realistic arity is far below that anyway.
        let hint_identity = width >= 64 || n2 <= (1usize << width);
        let first_network_var = self.sat.num_vars();

        let mut wires: Vec<Wire> = inputs.to_vec();

        // Batcher's bitonic sort, iterative form (depth log n2, no
        // recursion): pass `k` builds sorted blocks of size `k`; the
        // half-cleaner stride `j` merges them; direction per block from
        // `i & k`.  The final pass (`k == n2`) merges everything ascending.
        let mut k = 2usize;
        while k <= n2 {
            let mut j = k / 2;
            while j > 0 {
                for i in 0..n2 {
                    let partner = i ^ j;
                    if partner > i {
                        let ascending = (i & k) == 0;
                        self.compare_swap(&mut wires, i, partner, ascending);
                    }
                }
                j /= 2;
            }
            k *= 2;
        }

        // Strictly increasing chain over the sorted outputs, then
        // `out <=> AND(chain)` through a balanced AND-tree (the wide-clause
        // alternative propagates worse).
        let mut level: Vec<Sig> = Vec::with_capacity(n2 - 1);
        for gap in wires.windows(2) {
            let strict = self.sat.new_var();
            self.encode_ult_result(&gap[0], &gap[1], strict);
            level.push(Sig::Var(strict));
        }
        while level.len() > 1 {
            let mut next: Vec<Sig> = Vec::with_capacity(level.len() / 2 + 1);
            for pair in level.chunks(2) {
                let folded = if pair.len() == 2 {
                    self.gate_and(pair[0], pair[1])
                } else {
                    pair[0]
                };
                next.push(folded);
            }
            level = next;
        }
        match level.pop() {
            Some(root) => {
                self.wire(out, root);
            }
            None => {
                // Degenerate: a single wire is vacuously "strictly
                // increasing"; `distinct` of one argument is true.
                self.define([Lit::pos(out)]);
            }
        }

        if hint_identity {
            self.hint_identity_arrangement(first_network_var, inputs);
        }
        true
    }

    /// Dispatch-side eligibility for the order-encoding handoff (see
    /// `assert_formula_true`'s `Distinct` arm): arity above the pairwise
    /// threshold, every argument an already-blasted bit-vector of one
    /// width, no ground-constant argument (a pinned wire defeats the
    /// identity guidance – measured timeouts on constant-mixed shapes), and
    /// `n <= 2^width` so both the pigeonhole short-circuit and the identity
    /// arrangement hold.  `NIXIE_BV_DISTINCT_ORDER=0` disables.
    pub(super) fn distinct_order_dispatch_eligible(
        &self,
        args: &[TermId],
        manager: &TermManager,
    ) -> bool {
        const PAIRWISE_MAX_ARGS: usize = 32;
        if args.len() <= PAIRWISE_MAX_ARGS {
            return false;
        }
        if !self.config.knobs.bv_distinct_order {
            return false;
        }
        let Some(first) = self.slb(args[0]) else {
            return false;
        };
        let width = first.width;
        if width < 63 && args.len() > (1usize << width) {
            return false;
        }
        if manager
            .get(args[0])
            .is_some_and(|t| matches!(t.kind, TermKind::BitVecConst { .. }))
        {
            return false;
        }
        args.iter().all(|&a| {
            manager
                .get(a)
                .is_some_and(|t| !matches!(t.kind, TermKind::BitVecConst { .. }))
                && self.slb(a).is_some_and(|v| v.width == width)
        })
    }

    /// Build the bitonic network for an eligible dispatch-side `distinct`
    /// and pin its result var true.  Returns `false` – building nothing –
    /// when the builder refuses (size cap), so the caller falls back to the
    /// pairwise node.
    ///
    /// Pads are anonymous SAT variables (no `TermId` needs to exist for a
    /// wire that only the network ever sees).  If an already-asserted
    /// equality hits two of the arguments, the `distinct` is refuted on the
    /// spot – the guard the network cannot provide itself.
    pub(super) fn assert_distinct_order_network(
        &mut self,
        args: &[TermId],
        manager: &TermManager,
    ) -> bool {
        let width = self.slb(args[0]).map_or(0, |v| v.width);
        let arg_set: FxHashSet<TermId> = args.iter().copied().collect();
        // Assert-first guard: an equality already pinned between two
        // arguments refutes the pinned-true distinct outright.
        for &(a, b) in &self.asserted_eq_pairs {
            if arg_set.contains(&a) && arg_set.contains(&b) {
                self.assert_lit(Lit::pos(self.const_false));
                self.order_distinct_argsets.push(arg_set);
                return true;
            }
        }
        let n2 = args.len().next_power_of_two();
        let mut inputs: Vec<Wire> = Vec::with_capacity(n2);
        for &a in args {
            let Some(bits) = self.bv_bits(a) else {
                return false;
            };
            inputs.push(bits);
        }
        for _ in args.len()..n2 {
            let pad: Wire = (0..width).map(|_| self.sat.new_var()).collect();
            inputs.push(pad);
        }
        let out = self.sat.new_var();
        if !self.encode_distinct_order_network(out, &inputs) {
            return false;
        }
        self.pin_bool_var(out, true);
        self.order_distinct_argsets.push(arg_set);
        let _ = manager;
        true
    }

    /// One bitonic comparator: `c := wires[b] <u wires[a]`, then mux both
    /// wires (`min` to the ascending-low side, `max` to the high side).
    ///
    /// Both outputs are rebuilt from fresh mux gates so later stages read
    /// exactly this comparator's result; the folding gates keep constant
    /// inputs (narrow widths, constant arguments) nearly free.
    fn compare_swap(&mut self, wires: &mut [Wire], a: usize, b: usize, ascending: bool) {
        let wa = wires[a].clone();
        let wb = wires[b].clone();
        // c := b < a (the swap fires when the pair faces the wrong way for
        // its direction).
        let c = self.sat.new_var();
        self.encode_ult_result(&wb, &wa, c);

        let mut out_a: Wire = SmallVec::with_capacity(wa.len());
        let mut out_b: Wire = SmallVec::with_capacity(wa.len());
        for j in 0..wa.len() {
            // min = c ? b : a, max = c ? a : b.
            let min = self.gate_mux(Sig::Var(c), self.sig(wb[j]), self.sig(wa[j]));
            let max = self.gate_mux(Sig::Var(c), self.sig(wa[j]), self.sig(wb[j]));
            if ascending {
                out_a.push(self.sig_var(min));
                out_b.push(self.sig_var(max));
            } else {
                out_a.push(self.sig_var(max));
                out_b.push(self.sig_var(min));
            }
        }
        wires[a] = out_a;
        wires[b] = out_b;
    }

    /// Derive deterministic decision phases for the whole network under the
    /// identity arrangement, using the SAT core's own propagation as the
    /// circuit evaluator.
    ///
    /// A pinned input can conflict with its index even when a distinct
    /// arrangement exists. Keep those inputs and fill the other wires from
    /// the unused indices. If propagation conflicts, discard the hints.
    fn hint_identity_arrangement(&mut self, first_network_var: usize, inputs: &[Wire]) {
        // The guidance propagates the identity arrangement through the
        // *clauses* of the network; with deferred IR circuits those do not
        // exist yet, and the hint derives nothing (measured: the n=9
        // descent thrashed).  Materialize first – the clauses land in the
        // current build target, and defs created later re-materialize at
        // the window close.
        self.materialize_ir_pub();
        let snapshot = self.sat.trail_size();
        let mut lits: SmallVec<[Lit; 32]> = SmallVec::new();
        let trail = self.sat.trail();
        let pinned = |wire: &Wire| wire.iter().all(|&bit| trail.value(bit).is_defined());
        let mut reserved = vec![false; inputs.len()];
        for wire in inputs.iter().filter(|w| pinned(w)) {
            // Saturate so a wide pinned value never aliases a low index.
            let value = wire.iter().rev().fold(0usize, |acc, &bit| {
                acc.saturating_mul(2) | usize::from(trail.value(bit).is_true())
            });
            if let Some(slot) = reserved.get_mut(value) {
                *slot = true;
            }
        }
        // Each pinned wire reserves at most one index. There are at least
        // as many remaining indices as unpinned wires, including all pads.
        let free = (0..inputs.len()).filter(|&i| !reserved[i]);
        for (wire, i) in inputs.iter().filter(|w| !pinned(w)).zip(free) {
            for (j, &bit) in wire.iter().enumerate() {
                let set = j < usize::BITS as usize && (i >> j) & 1 == 1;
                lits.push(if set { Lit::pos(bit) } else { Lit::neg(bit) });
            }
        }
        let coherent = self.sat.assign_and_propagate_level0(&lits);
        if !coherent {
            // The arrangement already conflicts with clauses asserted on
            // these variables (pinned operands, other constraints): partial
            // hints would actively mislead, so record none.
            self.sat.restore_to_trail_size(snapshot);
            return;
        }
        // Read the derived values, then rewind before hinting (the trail
        // borrow must end before the next `&mut self.sat` call).
        let limit = self.sat.num_vars();
        let mut derived: SmallVec<[(Var, bool); 64]> = SmallVec::new();
        {
            let trail = self.sat.trail();
            for idx in 0..limit {
                let var = Var::new(idx as u32);
                let value = trail.value(var);
                if value.is_defined()
                    && (idx >= first_network_var || inputs.iter().any(|w| w.contains(&var)))
                {
                    derived.push((var, value.is_true()));
                }
            }
        }
        self.sat.restore_to_trail_size(snapshot);
        for (var, value) in derived {
            self.sat.set_deterministic_phase(var, value);
        }
    }
}

#[cfg(test)]
mod tests;
