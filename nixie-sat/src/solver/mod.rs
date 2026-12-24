//! CDCL SAT Solver

// The `impl Solver` halves, split out so this file holds the types and
// construction only (issue #64).
mod add;
mod config;
mod debug;
mod proof;
mod solve;
pub(crate) mod state;
mod stats;

mod bva;
mod bve;
mod conflict;
mod congruence;
mod decide;
mod eliminate;
pub(crate) mod equiv;
use self::equiv::EquivScratch;
mod factor;
pub mod heuristic;
mod incremental;
mod learn;
mod root_clause;
use eliminate::EliminationState;
use incremental::RetractScratch;
use learn::InprocBudgets;
use subsume::SubsumeScratch;
mod lucky;
mod probe;
mod propagate;
#[cfg(feature = "bcp-work")]
mod propagation_work;
#[cfg(feature = "bcp-work")]
pub use propagation_work::PropagationWork;
#[cfg(test)]
mod and_gate_tests;
#[cfg(test)]
mod binary_reason_tests;
#[cfg(test)]
mod eager_sub_tests;
#[cfg(test)]
mod fold_bve_skip_tests;
mod gate_subsume;
#[cfg(test)]
mod gate_subsume_tests;
#[cfg(test)]
mod give_up_tests;
#[cfg(test)]
mod otfs_tests;
#[cfg(test)]
mod relevancy_tests;
#[cfg(test)]
mod retired_clause_tests;
#[cfg(test)]
mod retract_tests;
mod search_ext;
#[cfg(test)]
mod ssr_binaries_tests;
mod subsume;
mod sweep;
mod transred;
mod walk;
mod xor;

pub use heuristic::{BoxedBranchingHeuristic, BranchingHeuristic, boxed_heuristic};

use crate::chb::CHB;
use crate::chrono::ChronoBacktrack;
use crate::clause::{ClauseDatabase, ClauseId};
use crate::knobs::SatKnobs;
use crate::literal::{LBool, Lit, Var};
use crate::lrb::LRB;
use crate::memory_opt::{MemoryAction, MemoryOptimizer};
use crate::prelude::*;
use crate::restart_model::{GlueAverages, Reluctant};
use crate::trail::{Reason, Trail};
use crate::vmtf::VMTF;
use crate::vsids::VSIDS;
use crate::watched::{CsrMode, WatchLists, Watcher};
use core::sync::atomic::{AtomicBool, Ordering};
use nixie_base::knob_table;
use nixie_base::knobs::{self, Value};
use smallvec::SmallVec;

/// One 64-position chunk of the shrink scan's `MF_SHRINKABLE` summary
/// (see [`Solver::shrink_summary`]).
#[derive(Debug, Clone, Copy)]
pub(super) struct ShrinkChunk {
    /// Block epoch this `bits` word belongs to; anything else reads as empty.
    pub(super) epoch: u64,
    /// Bit `i` set iff the literal at trail position `chunk*64 + i` is
    /// flagged `MF_SHRINKABLE` in that block. Exact within the block:
    /// every marking site sets it, the flagged set only grows, positions
    /// never move.
    pub(super) bits: u64,
}

impl ShrinkChunk {
    /// Fresh entry: epoch 0 is never a valid block epoch (the counter
    /// starts at 1 after the first bump), so `bits` is never consulted.
    pub(super) const EMPTY: ShrinkChunk = ShrinkChunk { epoch: 0, bits: 0 };
}

// Packed per-variable LRAT minimization flags (`Flags` in upstream), stored
// in [`Solver::lrat_flags`] indexed by `Var::index()`. The bit layout mirrors
// cadical's `Flags` fields used by `minimize.cpp`.
pub(super) const MF_KEEP: u8 = 1;
pub(super) const MF_POISON: u8 = 2;
pub(super) const MF_REMOVABLE: u8 = 4;
pub(super) const MF_ADDED: u8 = 8;
pub(super) const MF_SEEN: u8 = 16;
pub(super) const MF_SHRINKABLE: u8 = 32;

/// Convert a path to a UTF-8 string for the file tracers (which take `&str`,
/// faithful to upstream). Returns an error for non-UTF8 paths.
#[cfg(feature = "std")]
fn path_to_str(path: &std::path::Path) -> std::io::Result<&str> {
    path.to_str().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "proof file path must be valid UTF-8",
        )
    })
}

/// Binary implication graph for efficient binary clause propagation
/// For each literal L, stores the list of literals that are implied when L is false
/// (i.e., for binary clause (~L v M), when L is assigned false, M must be true)
/// Initial `lim.inprobe`: the first probe round fires once conflicts reach
/// the base interval (mirrors how `lim_elim` initializes from the config).
/// Initial probe-round conflict limit before the first solve re-derives it
/// from the formula size (see `init_rephase_limits`). Zero makes `inprobing`
/// never fire before a solve ran – probing mid-search only ever makes sense
/// after `init_rephase_limits` has sized the schedule to the input.
const INPROBE_INIT_LIMIT: u64 = u64::MAX;

/// Bound on the pre-search ELS fixpoint (`els_presearch`): each round
/// composes the substitution map and re-detects gates over the rewritten
/// clauses, so rounds after the first only pay off while new equivalences
/// keep surfacing.  4 covers gate-chains of nested congruences without
/// unbounded re-scanning (kissat `proberounds` defaults to 2 full probe
/// rounds, each of which re-runs its sub-passes to their own fixpoints).
const ELS_PRESEARCH_MAX_ROUNDS: u32 = 4;

#[derive(Debug, Clone)]
pub(super) struct BinaryImplicationGraph {
    /// CSR layout over literal codes: `code`'s primary span is
    /// `edges[span_start(code)..span_start(code)+live[code]]` where
    /// `span_start(code)` reads `span_end[code-1]` (`0` for `code == 0`).
    /// Fixed at [`Self::build_layout`]; only [`Self::live`] shrinks
    /// (deletions compact the span in place, order-preserving).
    span_end: Vec<u32>,
    /// Live length of each code's primary span (`<=` the span extent;
    /// doubles as the counting cursor between `build_reset` and
    /// `build_layout`, exactly like `RoundOccs::prim_len`).
    live: Vec<u32>,
    /// Flat edge storage: `(implied lit, clause id)`, id-ascending within
    /// each span by construction (rebuilds iterate ids ascending).
    edges: Vec<(Lit, ClauseId)>,
    /// Post-build appends per literal (learned binaries, gate-congruence
    /// sentinels, factoring products): every append's id is strictly
    /// greater than any id in the primary (ids are append-only and the
    /// primary froze at layout time), so primary-then-extra is globally
    /// id-ascending – the chronological order the old single per-literal
    /// `Vec` held.
    extra: Vec<Vec<(Lit, ClauseId)>>,
    /// Edges ever added (monotone).  With the trail's backtrack count and
    /// the clause database's own counter it dates a decision-time memo of
    /// "no clause of mine is unsatisfied" (`Solver::pick_branch_var`).
    added_ever: u64,
    /// 1 bit per code: whether `extra[code]` is nonempty (a short `extra`
    /// or a short bitset reads as all-empty, matching the lazy-`extra`
    /// contract).  The propagate hot path checks this bitset FIRST – one
    /// load of an L2-resident word – so the overwhelmingly-empty overflow
    /// lookups stop missing DRAM on the Vec-of-Vec headers (measured on
    /// the ASP class: extra_list was 23.8 % of a duthen-50 run and 95 % of
    /// 100M calls returned empty).
    extra_nonempty: Vec<u64>,
    /// Total live entries across all overflow lists (raised on push,
    /// lowered by the retain sites, zeroed by `clear`/rebuild).  Drives
    /// the mid-search CSR fold: when the post-build overflow grows to
    /// dominate the primary, the graph is rebuilt from the clause
    /// database so propagation stops chasing `Vec<Vec>` headers (the
    /// 81 %-nonempty case measured on minigzip predicate_561, where
    /// extra_list was 20.5 % of the run).
    extra_entries: usize,
}

/// Combined read view of one literal's BIG edges: the primary span then
/// the post-build overflow. Indexing, `len` and iteration cover both in
/// order, so every consumer sees exactly the old `&[(Lit, ClauseId)]`
/// sequence.
#[derive(Debug, Clone, Copy)]
pub(crate) struct BigList<'a> {
    primary: &'a [(Lit, ClauseId)],
    extra: &'a [(Lit, ClauseId)],
}

/// Iterator over a [`BigList`]'s combined view (primary span then
/// overflow).
pub(crate) type BigListIter<'a> = core::iter::Chain<
    core::slice::Iter<'a, (Lit, ClauseId)>,
    core::slice::Iter<'a, (Lit, ClauseId)>,
>;

impl BigList<'_> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.primary.len() + self.extra.len()
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.primary.is_empty() && self.extra.is_empty()
    }

    pub(crate) fn iter(&self) -> BigListIter<'_> {
        self.primary.iter().chain(self.extra.iter())
    }
}

impl core::ops::Index<usize> for BigList<'_> {
    type Output = (Lit, ClauseId);

    #[inline]
    fn index(&self, i: usize) -> &(Lit, ClauseId) {
        if i < self.primary.len() {
            &self.primary[i]
        } else {
            &self.extra[i - self.primary.len()]
        }
    }
}

/// Start offset of `code`'s primary span (`span_end` stores exclusive ends).
#[inline]
fn big_span_start(span_end: &[u32], code: usize) -> usize {
    if code == 0 {
        0
    } else {
        span_end[code - 1] as usize
    }
}

impl BinaryImplicationGraph {
    fn new(num_vars: usize) -> Self {
        let n = num_vars * 2;
        Self {
            span_end: vec![0; n],
            live: vec![0; n],
            edges: Vec::new(),
            extra: vec![Vec::new(); n],
            extra_nonempty: vec![0; n.div_ceil(64)],
            extra_entries: 0,
            added_ever: 0,
        }
    }

    /// Total live edges and their allocation slack (diagnostics:
    /// `NIXIE_MEM_STATS`). The CSR primary is exact-size by construction;
    /// the only slack is the flat buffer's own `Vec` margin and the
    /// lazily-allocated overflow lists.
    pub(crate) fn edge_accounting(&self) -> (usize, usize) {
        let edges: usize = self.live.iter().map(|&l| l as usize).sum::<usize>()
            + self.extra.iter().map(Vec::len).sum::<usize>();
        let cap: usize =
            self.edges.capacity() + self.extra.iter().map(Vec::capacity).sum::<usize>();
        (edges, cap)
    }

    fn resize(&mut self, num_vars: usize) {
        self.ensure_codes(num_vars * 2);
    }

    /// Grow the code-indexed arrays to at least `n` codes, preserving the
    /// CSR invariant: every new code's span is empty and starts where the
    /// last existing span ended (`span_end`'s new entries copy the current
    /// total – filling 0 would alias code 0's span and misread its edges
    /// as the new code's after a mid-search `new_var` growth).
    fn ensure_codes(&mut self, n: usize) {
        if n <= self.span_end.len() {
            return;
        }
        let fill = self.span_end.last().copied().unwrap_or(0);
        self.span_end.resize(n, fill);
        self.live.resize(n, 0);
        self.extra_nonempty.resize(n.div_ceil(64), 0);
        // `extra` (the per-literal overflow lists) grows LAZILY on first
        // append: materializing one empty `Vec` header per code zeroed
        // 24 bytes x 2*num_vars – 380 MB of page-faulted writes on the
        // 7.9M-var anatomy, `extend_with`'s 7.4% of the whole load run –
        // for lists that stay empty outside search-time appends (learned
        // binaries, congruence sentinels, factoring products).  Readers
        // go through `extra_of`, which treats a short `extra` as all-
        // empty; `extra_push` extends it to the touched index on demand.
        // The CSR invariant note above is unaffected: `span_end`/`live`
        // still resize eagerly (every code's span is addressable).
    }

    /// Overflow list of `code` under the lazy-`extra` contract: codes
    /// beyond `extra`'s length have no overflow entries.
    #[inline]
    pub(crate) fn extra_list(&self, code: usize) -> &[(Lit, ClauseId)] {
        // Bitset guard first: the empty case (95 % of calls on
        // binary-dense cells) resolves with one load of a bitset word
        // instead of a Vec-of-Vec header line.
        if !self.extra_has(code) {
            return &[];
        }
        self.extra.get(code).map_or(&[], Vec::as_slice)
    }

    /// Whether `code`'s overflow list is nonempty, from the presence
    /// bitset (kept exact at every `extra` mutation; a short bitset is
    /// all-zero by the same lazy contract as a short `extra`).
    #[inline]
    fn extra_has(&self, code: usize) -> bool {
        self.extra_nonempty
            .get(code >> 6)
            .is_some_and(|word| word & (1 << (code & 63)) != 0)
    }

    fn add(&mut self, lit: Lit, implied: Lit, clause_id: ClauseId) {
        self.added_ever = self.added_ever.wrapping_add(1);
        let idx = lit.code() as usize;
        self.ensure_codes(idx + 1);
        self.extra_push(idx, (implied, clause_id));
    }

    /// Append to `code`'s overflow list, growing the (lazily short)
    /// `extra` to cover the index first.
    fn extra_push(&mut self, idx: usize, edge: (Lit, ClauseId)) {
        if idx >= self.extra.len() {
            self.extra.resize(idx + 1, Vec::new());
        }
        self.extra[idx].push(edge);
        self.extra_entries += 1;
        if idx >= self.extra_nonempty.len() * 64 {
            // `add` ran `ensure_codes(idx + 1)` first, which sizes the
            // bitset; this branch is unreachable defense, not a path.
            self.extra_nonempty.resize(idx / 64 + 1, 0);
        }
        self.extra_nonempty[idx / 64] |= 1 << (idx % 64);
    }

    /// Read view of `lit`'s edges (primary span then overflow).
    pub(crate) fn get(&self, lit: Lit) -> BigList<'_> {
        let code = lit.code() as usize;
        let start = big_span_start(&self.span_end, code);
        let plen = self.live[code] as usize;
        BigList {
            primary: &self.edges[start..start + plen],
            extra: self.extra_list(code),
        }
    }

    /// `(start, live_len)` of `code`'s primary span in the flat buffer –
    /// the propagation hot loop's snapshot (index-based iteration, no
    /// borrow held across `&mut self` calls).
    #[inline]
    pub(crate) fn span_of(&self, code: usize) -> (usize, usize) {
        (
            big_span_start(&self.span_end, code),
            self.live[code] as usize,
        )
    }

    /// Copy the primary edge at flat-buffer index `at`.
    #[inline]
    pub(crate) fn edge_at(&self, at: usize) -> (Lit, ClauseId) {
        self.edges[at]
    }

    /// Overflow length of `code`'s post-build list.
    #[inline]
    pub(crate) fn extra_len(&self, code: usize) -> usize {
        self.extra_list(code).len()
    }

    /// Copy the overflow edge `(code, i)`.
    #[inline]
    pub(crate) fn extra_at(&self, code: usize, i: usize) -> (Lit, ClauseId) {
        self.extra_list(code)[i]
    }

    /// Iterate every edge as `(trigger, implied, clause_id)`, in key order.
    /// Debug-invariant use (BIG-authoritative BCP backing check): the hot
    /// loop trusts edges without a liveness probe, so every non-sentinel
    /// edge must reference a live binary clause.
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    pub(crate) fn iter(&self) -> impl Iterator<Item = (Lit, Lit, ClauseId)> + '_ {
        self.span_end.iter().enumerate().flat_map(|(code, _)| {
            let from = Lit::from_code(code as u32);
            let start = big_span_start(&self.span_end, code);
            let plen = self.live[code] as usize;
            self.edges[start..start + plen]
                .iter()
                .chain(self.extra_list(code).iter())
                .map(move |&(to, cid)| (from, to, cid))
        })
    }

    fn clear(&mut self) {
        self.span_end.iter_mut().for_each(|e| *e = 0);
        self.live.iter_mut().for_each(|l| *l = 0);
        self.edges.clear();
        self.extra.iter_mut().for_each(Vec::clear);
        self.extra_nonempty.iter_mut().for_each(|w| *w = 0);
        self.extra_entries = 0;
    }

    /// Release allocation slack (`shrink_to_fit`) after a full rebuild.
    ///
    /// The CSR primary is exact-size the moment [`Self::build_layout`]
    /// sized it, so this only tightens the flat buffer's `Vec` margin and
    /// the overflow lists. It deliberately does NOT fold non-empty
    /// overflow into the primary: the fold would have to grow the flat
    /// buffer (a full realloc – a 2x transient on binary-dense
    /// instances), and every current caller runs it with empty overflow
    /// straight after a rebuild.
    fn shrink(&mut self) {
        self.edges.shrink_to_fit();
        self.extra.iter_mut().for_each(Vec::shrink_to_fit);
    }

    /// Remove the edge belonging to `clause_id` keyed under `trigger`.
    /// Used to purge binary implications when a clause is retracted so the graph
    /// does not accumulate stale (and, after slot reuse, misleading) edges.
    /// The primary span is compacted in place (order-preserving memmove) so
    /// per-literal id-ascending order – the walk's merge contract – never
    /// breaks; the overflow is `retain`ed like the old per-literal `Vec`.
    fn remove_clause_edges(&mut self, trigger: Lit, clause_id: ClauseId) {
        let idx = trigger.code() as usize;
        if idx >= self.live.len() {
            return;
        }
        let start = big_span_start(&self.span_end, idx);
        let plen = self.live[idx] as usize;
        if let Some(pos) = self.edges[start..start + plen]
            .iter()
            .position(|&(_, cid)| cid == clause_id)
        {
            self.edges
                .copy_within(start + pos + 1..start + plen, start + pos);
            self.live[idx] -= 1;
            return;
        }
        if idx < self.extra.len() {
            let before = self.extra[idx].len();
            self.extra[idx].retain(|&(_, cid)| cid != clause_id);
            self.extra_entries -= before - self.extra[idx].len();
            if self.extra[idx].is_empty() {
                self.extra_nonempty[idx / 64] &= !(1 << (idx % 64));
            }
        }
    }

    /// [`Self::remove_clause_edges`] for a list holding at most `max_len`
    /// live edges – the removal costs what it always did (a scan and a
    /// move of at most `max_len` entries).  Returns `false`, having removed
    /// nothing, when the list is longer: such a list is retracted in one
    /// pass by the caller that has several of the batch's clauses under it
    /// ([`Solver::retract_clauses`], via [`Self::remove_marked_edges`]),
    /// and `true` when the edge is gone or there was no list to hold it.
    ///
    /// The overflow list's length is read only on the fallback path, after
    /// the primary span has missed, so a short list costs one compare over
    /// the unbounded removal.
    fn remove_clause_edges_short(
        &mut self,
        trigger: Lit,
        clause_id: ClauseId,
        max_len: usize,
    ) -> bool {
        let idx = trigger.code() as usize;
        if idx >= self.live.len() {
            return true;
        }
        let start = big_span_start(&self.span_end, idx);
        let plen = self.live[idx] as usize;
        if plen > max_len {
            return false;
        }
        if let Some(pos) = self.edges[start..start + plen]
            .iter()
            .position(|&(_, cid)| cid == clause_id)
        {
            self.edges
                .copy_within(start + pos + 1..start + plen, start + pos);
            self.live[idx] -= 1;
            return true;
        }
        if idx < self.extra.len() {
            let extra = &mut self.extra[idx];
            if extra.len() > max_len {
                return false;
            }
            let before = extra.len();
            extra.retain(|&(_, cid)| cid != clause_id);
            self.extra_entries -= before - extra.len();
            if extra.is_empty() {
                self.extra_nonempty[idx / 64] &= !(1 << (idx % 64));
            }
        }
        true
    }

    /// Order-preserving compaction of ONE primary span against `dead`: the
    /// `plen` edges at `read` are sifted down to `write` (which may equal
    /// `read` – the in-place, per-trigger form), dropping every edge whose
    /// clause id is marked; returns the number kept.  `read >= write` always
    /// (the cursor trails, never leads), so sifting in place is safe.
    fn sift_span(&mut self, read: usize, write: usize, plen: usize, dead: &[bool]) -> usize {
        let mut kept = 0usize;
        for i in 0..plen {
            let edge = self.edges[read + i];
            if !dead.get(edge.1.index()).copied().unwrap_or(false) {
                self.edges[write + kept] = edge;
                kept += 1;
            }
        }
        kept
    }

    /// Order-preserving compaction of `code`'s overflow list against `dead`
    /// (`retain`: the overflow is an ordinary `Vec`).  A no-op for a code
    /// without one.
    fn sift_extra(&mut self, code: usize, dead: &[bool]) {
        let Some(extra) = self.extra.get_mut(code) else {
            return;
        };
        let before = extra.len();
        extra.retain(|&(_, cid)| !dead.get(cid.index()).copied().unwrap_or(false));
        self.extra_entries -= before - extra.len();
        if extra.is_empty() {
            self.extra_nonempty[code / 64] &= !(1 << (code % 64));
        }
    }

    /// Remove, in one order-preserving pass, every edge marked in `dead`
    /// from `trigger`'s list (the batched form of [`Self::remove_clause_edges`]).
    ///
    /// [`Self::remove_clause_edges`] costs a scan of the list per retracted
    /// clause, so a batch whose clauses share a trigger is quadratic in
    /// that list (16,000 binary clauses under one trigger: 28 ms to pop,
    /// against 0.2 ms when their triggers are disjoint).  One pass drops
    /// them all and leaves exactly the survivor sequence the per-edge
    /// removals leave: both remove the marked edges and keep every other
    /// edge in place.
    ///
    /// Worth its bookkeeping only for a list holding two or more batch
    /// edges; for a single one the caller keeps the per-edge removal, whose
    /// scan-and-move is the cheaper constant.
    fn remove_marked_edges(&mut self, dead: &[bool], trigger: Lit) {
        let idx = trigger.code() as usize;
        if idx >= self.live.len() {
            return;
        }
        let start = big_span_start(&self.span_end, idx);
        let plen = self.live[idx] as usize;
        let kept = self.sift_span(start, start, plen, dead);
        self.live[idx] = kept as u32;
        // The presence bitset first, like the propagation hot path: a
        // trigger without an overflow list (the overwhelmingly common
        // one) costs one load here and no `extra` bookkeeping.
        if self.extra_has(idx) {
            self.sift_extra(idx, dead);
        }
    }

    /// Bulk dead-edge compaction (the factor pass's analogue of kissat's
    /// eager O(1) watch removal, amortized): drop every primary edge and
    /// overflow entry whose clause id is `dead[cid]`, preserving per-code
    /// order.  Only valid between rounds – propagation never runs on a
    /// tombstoned graph (the caller rebuilds before re-propagating).
    ///
    /// The read cursor walks the ORIGINAL span offsets (running sum of the
    /// pre-compaction `live` counts) while the write cursor trails it at
    /// the compacted prefix – reading at the rewritten `span_end` offsets
    /// instead (the bug this replaced) made every literal after the first
    /// dropped edge read the wrong span and silently emptied the graph
    /// mid-pass.
    pub(crate) fn compact_dead(&mut self, dead: &[bool]) {
        let n = self.live.len();
        let mut write = 0usize;
        let mut orig_start = 0usize;
        let mut new_prefix = 0u32;
        for code in 0..n {
            // Individual retirement can leave slack before the next span.
            // Preserve its old physical boundary before rewriting span_end.
            let orig_end = self.span_end[code] as usize;
            let plen = self.live[code] as usize;
            let kept = self.sift_span(orig_start, write, plen, dead);
            write += kept;
            orig_start = orig_end;
            self.live[code] = kept as u32;
            new_prefix += kept as u32;
            self.span_end[code] = new_prefix;
        }
        self.edges.truncate(write);
        for code in 0..self.extra.len() {
            self.sift_extra(code, dead);
        }
    }

    /// Whether the post-build overflow has grown to dominate the CSR
    /// primary enough that folding it back (a `refresh_binary_graph`
    /// rebuild) pays for itself: each fold costs O(primary + overflow)
    /// and the trigger requires `overflow >= primary`, so the amortized
    /// cost per appended overflow edge is O(1) (doubling argument).  The
    /// floor avoids rebuilding tiny graphs.
    pub(crate) fn should_fold_overflow(&self) -> bool {
        self.extra_entries >= 1_000_000 && self.extra_entries >= self.edges.len()
    }

    // ======== two-phase CSR build (count, layout, fill) ========

    /// Reset to an empty graph over `num_vars` variables, keeping the
    /// flat buffer's allocation for the fill pass to reuse.
    fn build_reset(&mut self, num_vars: usize) {
        self.resize(num_vars);
        self.clear();
    }

    /// Counting pass: bump once per edge that the fill pass will add
    /// under `trigger`. `live` accumulates the counts until
    /// [`Self::build_layout`].
    #[inline]
    fn build_count(&mut self, trigger: Lit) {
        let code = trigger.code() as usize;
        let Some(count) = self.live[code].checked_add(1) else {
            panic!("binary span count overflow");
        };
        self.live[code] = count;
    }

    /// Freeze the layout from the counts: exact span ends, exact-size flat
    /// buffer. `live` is reset to 0 and doubles as the fill cursor.
    fn build_layout(&mut self) {
        // Reject overflow before modifying any span boundary or fill cursor.
        let Some(total) = self
            .live
            .iter()
            .try_fold(0u32, |acc, &n| acc.checked_add(n))
        else {
            panic!("binary edge extent overflow");
        };
        let mut acc = 0u32;
        for (end, &count) in self.span_end.iter_mut().zip(self.live.iter()) {
            acc += count;
            *end = acc;
        }
        assert_eq!(acc, total);
        self.edges.clear();
        self.edges
            .resize(acc as usize, (Lit::pos(Var::new(0)), ClauseId::new(0)));
        self.live.iter_mut().for_each(|l| *l = 0);
    }

    /// Fill pass: write one edge at `trigger`'s cursor and advance it.
    /// Must interleave exactly like the counting pass did. Indexes the
    /// flat buffer directly: a count/fill mismatch must panic, not
    /// silently drop an edge (a missing BIG edge is a lost propagation).
    #[inline]
    fn build_edge(&mut self, trigger: Lit, implied: Lit, clause_id: ClauseId) {
        let code = trigger.code() as usize;
        let at = big_span_start(&self.span_end, code) + self.live[code] as usize;
        // Checking the whole edge pool cannot detect an overfilled span:
        // the next slot may belong to a different literal.
        assert!(
            at < self.span_end[code] as usize,
            "binary count/fill mismatch"
        );
        self.edges[at] = (implied, clause_id);
        self.live[code] += 1;
    }
}

/// Result from a theory check
#[derive(Debug, Clone)]
pub enum TheoryCheckResult {
    /// Theory is satisfied under current assignment
    Sat,
    /// Theory detected a conflict, returns conflict clause literals
    Conflict(SmallVec<[Lit; 8]>),
    /// Theory propagated new literals (lit, reason clause)
    Propagated(Vec<(Lit, SmallVec<[Lit; 8]>)>),
}

/// Callback trait for theory solvers
/// The CDCL(T) solver implements this to receive theory callbacks
pub trait TheoryCallback {
    /// Called when a literal is assigned
    /// Returns a theory check result
    fn on_assignment(&mut self, lit: Lit) -> TheoryCheckResult;

    /// A theory-proposed decision for the next branch, consulted before
    /// the SAT heuristic picks freely. `None` (the default) leaves
    /// branching entirely to the heuristic. The search skips a proposal
    /// whose literal is already assigned, so proposals may be stale –
    /// this is a heuristic channel only: any literal it returns is a
    /// legal decision, and the soundness of the search does not depend
    /// on it. (MonoSAT's `-decide-theories` is the reference design.)
    fn suggest_decision(&mut self) -> Option<Lit> {
        None
    }

    /// Called after propagation is complete to do a full theory check
    fn final_check(&mut self) -> TheoryCheckResult;

    /// Called when the decision level increases
    fn on_new_level(&mut self, _level: u32) {}

    /// Called when backtracking
    fn on_backtrack(&mut self, level: u32);

    /// Whether this callback carries *theory* constraints beyond the Boolean
    /// clause set.
    ///
    /// This is a soundness signal, not a capability flag.  Pure-literal
    /// elimination inside `Solver::inprocess` deletes original clauses on
    /// the promise that the pure variable can be pinned to one polarity
    /// without loss.  In a pure SAT search every clause added later is
    /// *entailed* by the current set, so the promise holds.  A real theory
    /// callback breaks it: theory lemmas and propagations can legitimately
    /// force the opposite polarity of a variable whose Boolean occurrences
    /// are one-sided, and `save_model`'s pure-literal reconstruction would
    /// then hand back a model the theory never blessed.  The default
    /// (`false`, e.g. the no-op callback [`Solver::solve`] uses) keeps
    /// inprocessing fully enabled; real theory callbacks return `true` and
    /// `Solver::inprocess` skips only the pure-literal pass (subsumption
    /// and strengthening are entailment-based and stay sound either way).
    fn is_real_theory(&self) -> bool {
        false
    }

    /// Whether [`Self::record_lemma`] actively stores lemmas (certified / proof
    /// mode).  When `false`, the CDCL(T) loop skips constructing per-propagation
    /// lemma clauses (issue #146).
    fn records_lemmas(&self) -> bool {
        false
    }

    /// Record a **theory lemma**: the disjunction of exactly these literals
    /// is valid in the theory. Called from the CDCL(T) loop for every
    /// theory conflict clause and every propagation explanation
    /// (materialized or lazy). Downstream consumers – certified mode's
    /// independently verified EUF lemma pass – treat the recording as a
    /// *candidate*: nothing is trusted until the consumer re-verifies it.
    /// Default: not recorded.
    fn record_lemma(&mut self, _clause: &[Lit]) {}

    /// Whether this callback has given up on the current search, so that
    /// every answer it gives from here on is [`TheoryCheckResult::Sat`] by
    /// construction: it dropped a conflict it could not afford or justify,
    /// or it stopped checking altogether.
    ///
    /// Such a `Sat` is a signal, not a verdict. The search reads this at the
    /// top of its loop, beside its own budgets, and ends with
    /// [`SolverResult::Unknown`] there. Without it a dropped conflict only
    /// silences the callback: the search goes on deciding, conflict-free,
    /// feeding each decision to a theory that has already refuted the
    /// assignment, until the assignment is complete – which on
    /// `QF_IDL/vlsat3_c87` under a budget of one conflict was 10,643
    /// decisions and 27 s on a 20,000-assertion prefix of the goal, and no
    /// answer in 900 s on the whole of it (issue #264).
    ///
    /// The default (`false`) is right for a callback that never withholds
    /// an answer.
    fn search_must_stop(&self) -> bool {
        false
    }
}

/// Result of SAT solving
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverResult {
    /// Satisfiable
    Sat,
    /// Unsatisfiable
    Unsat,
    /// Unknown (e.g., timeout, resource limit)
    Unknown,
}

/// Outcome of [`Solver::pre_check_effective_unit`], resolved *before* any
/// watches are chosen for a new clause in [`Solver::add_clause`].
pub(crate) enum PreAttachOutcome {
    /// Already satisfied by the current assignment, or simply not
    /// effectively unit (2+ literals still undefined). Either way, nothing
    /// special is needed: add and watch the clause normally.
    Ordinary,
    /// Every literal is false and, after resolving level-0-only facts via
    /// [`Solver::backtrack_to_root`] where needed, still is: an
    /// unconditional (level-0) conflict. The caller must set
    /// `trivially_unsat` and return `false` without adding the clause.
    UnconditionalConflict,
    /// The clause is an effective unit (every literal false except this one,
    /// which is undefined) and every false literal is confirmed to be a
    /// permanent level-0 fact. The caller must force this literal via
    /// `Trail::assign_propagation_at(_, clause_id, 0)` once the clause has
    /// been inserted and its `ClauseId` is known (not yet, at the point this
    /// outcome is produced).
    ForceUnitAtLevelZero(Lit),
}

/// Solver configuration
#[derive(Clone)]
pub struct SolverConfig {
    /// Restart interval (number of conflicts)
    pub restart_interval: u64,
    /// Restart multiplier for geometric restarts
    pub restart_multiplier: f64,
    /// Clause deletion threshold
    pub clause_deletion_threshold: usize,
    /// Variable decay factor
    pub var_decay: f64,
    /// Clause decay factor
    pub clause_decay: f64,
    /// Random polarity probability (0.0 to 1.0)
    pub random_polarity_prob: f64,
    /// Random-polarity probability override while in **stable** mode
    /// (cadical parity: random decisions default OFF and phase guidance is
    /// a stable-mode mechanism – target phases; the standing-gap loss-class
    /// files are model-finding instances where 2 % random polarity provably
    /// breaks phase-guided descent).  `None` ⇒ same as
    /// `random_polarity_prob` (the historical behaviour).
    pub random_polarity_prob_stable: Option<f64>,
    /// Restart strategy: "luby" or "geometric"
    pub restart_strategy: RestartStrategy,
    /// Enable lazy hyper-binary resolution.  Off in every preset
    /// ([`crate::ConfigPreset`]): UNSOUND (wrong UNSAT) + ~12x slower on
    /// mrpp; see `check_hyper_binary_resolution`.
    pub enable_lazy_hyper_binary: bool,
    /// Use CHB instead of VSIDS for branching
    pub use_chb_branching: bool,
    /// Use LRB (Learning Rate Branching) for branching
    pub use_lrb_branching: bool,
    /// Enable inprocessing (periodic preprocessing during search)
    pub enable_inprocessing: bool,
    /// Enable equivalent-literal substitution (SCC on the binary implication
    /// graph) as a one-shot pre-search pass. Sound and well-tested (50k+
    /// differential fuzz vs the un-substituted path), but OFF by default: it
    /// folds equivalent variables out of the search, which is incompatible with
    /// incremental/AllSAT clients that reference original variables between
    /// solve() calls, and on the one structured benchmark with many
    /// equivalences (`longmult15`, 29% of vars in SCCs) it does not help –
    /// CaDiCaL's edge there is pure search quality, not structural collapse.
    /// Enable for one-shot solving of binary-heavy formulas where collapsing
    /// equivalences is expected to pay off.
    pub enable_equiv_substitution: bool,
    /// Whether equivalent-literal substitution augments the binary
    /// implication graph with congruences inferred from AND/XOR gates
    /// (multiplier / adder structure) before SCC. Default `true`.
    pub enable_gate_congruence: bool,
    /// Enable bounded variable elimination (BVE / SatELite) as a one-shot
    /// pre-search pass. Eliminates variables by resolving their clauses when
    /// the resolvents don't grow the formula, with model reconstruction. The
    /// most foundational SAT preprocessing technique. Off by default (same
    /// incremental/AllSAT caveat as substitution).
    pub enable_bve: bool,
    /// Structured bounded variable addition (k-way common-literal-set
    /// extraction, pre-search slice; `solver/bva.rs`).  Default off: this
    /// is a first slice pending its corpus study – see
    /// `agent/memory/studies/2026-08-sbva.md`.  Experiment knob `NIXIE_SBVA=1`
    /// (and `NIXIE_SBVA_NULL=1` for the matched-null arm).
    pub enable_sbva: bool,
    /// Mid-search structured BVA (`solver/bva.rs`, the inprocessing-round
    /// slice): candidate introductions fired inside `inprocess()` rounds
    /// under effort budgets, with mid-search hygiene (live-reason groups
    /// skipped, eliminator re-marking, watch/BIG rebuild + re-propagation
    /// after introductions).  Default off – study arm
    /// `agent/memory/studies/2026-09-07-inproc-effort-schedule.md` follow-up #0
    /// (kissat's `factor` owns up to 71 % of its ticks on the worker
    /// class).  Knobs `NIXIE_BVA_MID=1` / `NIXIE_BVA_MID_NULL=1` in
    /// the `cnf_solve` example.
    pub enable_mid_bva: bool,
    /// Matched null for [`Self::enable_mid_bva`]: identical candidate
    /// generation, budgets and application, scrambled rank key
    /// (`mid_bva_null`).
    pub mid_bva_null: bool,
    /// Mid-search AND-gate factoring (`solver/bva.rs`, the kissat
    /// `factor`-class rewrite: shared-tail binary groups collapse onto a
    /// fresh hub variable).  Rides the same `inprocess()` BVA block;
    /// default off.  Knobs `NIXIE_ANDGATE=1` / `NIXIE_ANDGATE_NULL=1`.
    pub enable_mid_andgate: bool,
    /// Matched null for [`Self::enable_mid_andgate`] (scrambled rank).
    pub mid_andgate_null: bool,
    /// Inprocessing interval (number of conflicts between inprocessing)
    pub inprocessing_interval: u64,
    /// Conflict interval between elimination phases (cadical `elimint`,
    /// default 2000). The next phase is additionally gated on new units or
    /// newly marked variables, and the interval grows with the phase count
    /// (`elimint * (phases + 1)`).
    pub elim_interval: u64,
    /// Enable chronological backtracking
    pub enable_chronological_backtrack: bool,
    /// cadical `chronoreusetrail`: on a short jump, stop above the
    /// best-bumped variable of the discarded region to keep trail content
    /// (`analyze.cpp::determine_actual_backtrack_level`).  Requires the
    /// level-filtered trail (landed with it).  Default **off**: cadical
    /// defaults it on, but our measurements are neutral-to-slightly-negative
    /// (single-seed tracking 0.92× paired, bimodal per file; 10-seed null
    /// study p=0.14) – see
    /// agent/memory/studies/2026-08-chronoreusetrail-rejected.md.  Revisit with a
    /// full multi-seed study before flipping.
    pub chrono_reuse: bool,
    /// Per-solver max-gap restart floor (the portfolio arm's config-level
    /// form of `NIXIE_RESTART_MAXGAP`; `None` = off).  Fires a focused
    /// restart whenever the gap since the last restart reaches this many
    /// conflicts – the flat MiniSAT-lineage floor whose measured operating
    /// point is 1000 (tail geomean 1.46×, worker_550 2.18× 10/10, 6s167
    /// 0.99×; 2026-09-07 campaign max-gap matrix).  A default flip failed
    /// the solved-at-cap bar corpus-wide, so this stays per-arm /
    /// env-gated; the config field exists so portfolio arms can carry it
    /// without process-global env.
    pub restart_maxgap: Option<u64>,
    /// Drought-gated max-gap floor (config form of
    /// `NIXIE_RESTART_DROUGHT_MAXGAP`; `None` = off).  Same flat floor as
    /// [`SolverConfig::restart_maxgap`] but armed only while the fast glue
    /// EMA is above the drought glue gate (see learn.rs) – the uniform-huge-glue
    /// signature (measured class: avg LBD 224-762; everything the ungated
    /// floor hurts sits at ≤26).  Inert by construction off the class.
    pub restart_drought_maxgap: Option<u64>,
    /// Late-enable gate for `chrono_reuse` (cadical `chronoreusetrail`):
    /// reuse stops fire only once the search has seen this many conflicts.
    /// **Measured dead as a default** (standing-gap study, 2026-08-21):
    /// the ungated port's residue wins need reuse from conflict 0 – a
    /// 400 k gate captured 0/25 residue files while still flipping (and
    /// losing) noL, whose default trajectory runs 1.5 M conflicts.  Kept
    /// as A/B infrastructure with `NIXIE_CHRONO_REUSE_AFTER`;
    /// `0` = always active when `chrono_reuse` is on.
    pub chrono_reuse_after: u64,
    /// Debug knob (`NIXIE_CHRONO_ALWAYS=1`): force chronological backtracking
    /// on every non-unit conflict (cadical `chronoalways`).  Exercises the
    /// out-of-order trail paths far more densely than the distance-threshold
    /// heuristic does.
    #[doc(hidden)]
    pub chrono_always: bool,
    /// Run the inprocessing passes as an unconditional **pre-search
    /// collapse** (BVE fixpoint, ELS one-shot, inprocess/vivify pre-passes)
    /// instead of deferring them to the conflict schedule.  Default `false`
    /// (cadical parity: CaDiCaL schedules every pass on the conflict clock –
    /// its first elimination lands around 1e4 conflicts – so instances that
    /// solve early never pay for or get structurally damaged by the passes;
    /// measured on ITC2021_Early_3: cadical eliminates zero variables and
    /// finishes in 1164 conflicts, our pre-search collapse eliminated 1903
    /// and needed 5040; with conflict scheduling the stack matches the
    /// default exactly there and keeps its hard-file wins, 48/60 paired
    /// files faster, geomean 6.3×, sign p<1e-4 over 10 seeds – see
    /// agent/memory/studies/2026-08-inprocessing-schedule.md; the rule it
    /// measures under is ADR 0003's).
    pub presearch_collapse: bool,

    /// Pre-search equivalent-literal extraction at full effort (kissat
    /// `probe_initially` shape; follow-up to the 2026-09-05 gating study):
    /// with `enable_equiv_substitution` also set, iterate the ELS round
    /// (SCC fold + AND/XOR gate-congruence augmentation) to a bounded
    /// fixpoint *before* search and consume the mid-search one-shot latch.
    /// Default off pending its corpus A/B.
    pub els_presearch: bool,

    /// Binary-chain factoring (kissat `factor.c` first slice;
    /// `solver/factor.rs`): replaces `(f v q_i)` groups whose partners
    /// share `g`-implications with dividers + quotients over a fresh
    /// variable.  Equisatisfiable, model-preserving, deterministic
    /// budgets.  Default off pending the corpus A/B (measured motivation:
    /// kissat's `--factor=0` knockout costs it 21.5x conflicts on
    /// worker_550).
    pub enable_factoring: bool,

    /// Pre-search XOR (parity) reasoning, phase-seeding slice
    /// (`solver/xor.rs`): strict parity-class detection + GF(2) Gaussian
    /// elimination + phase seeding of the solution.  Default off pending
    /// the corpus A/B.
    pub enable_xor_reasoning: bool,
    /// Chronological backtracking threshold (max distance from assertion level)
    pub chrono_backtrack_threshold: u32,
    /// Cap on the Luby restart multiplier. The Luby sequence grows as 2^k, so
    /// without a cap the restart interval explodes on long runs into
    /// multi-10k-conflict grinds (a 3-30x slowdown vs cadical on r3sat
    /// n300/n350). 0 = uncapped (legacy). Default caps at 1024× the base
    /// restart interval.
    pub luby_cap: u64,
    /// Enable the cadical-style stable/focused restart schedule: alternate
    /// focused mode (frequent restarts, `focused_luby_cap`) and stable mode
    /// (rare restarts + rephase) on a quadratically-growing conflict schedule.
    /// Default true. Makes restart aggressiveness adaptive to the instance
    /// instead of a single fixed cap.
    pub enable_stabilize: bool,
    /// Enable clause **shrinking** (cadical `opts.shrink == 3`, its default):
    /// per decision-level block of the raw 1-UIP clause, run a mini 1-UIP
    /// analysis restricted to that level and replace the whole block by its
    /// block-UIP literal (`shrink.cpp`).  This is cadical's default learned-
    /// clause improvement and supersedes plain recursive minimization there
    /// (the minimizer remains the in-block fallback and the LRAT path).
    /// Default true (cadical parity; measured before landing – see
    /// `agent/memory/studies/`).
    pub enable_shrink: bool,
    /// Base conflict interval for the first stable/focused switch; subsequent
    /// intervals grow quadratically (`base × phase²`).
    pub stabilize_base: u64,
    /// Luby restart cap used in *focused* mode (frequent restarts). Stable
    /// mode restarts uncapped (rare). 0 = uncapped.
    pub focused_luby_cap: u64,
    /// Use VMTF (variable move-to-front) as the decision heuristic instead
    /// of VSIDS – cadical's default focused-mode branching.
    pub use_vmtf: bool,
    /// Use the cadical focused-mode VMTF scores under the stable/focused
    /// schedule (VMTF while focused, VSIDS while stable).  `false` runs VSIDS
    /// in both modes – the z3 `smt_context` behaviour, which suits CDCL(T):
    /// theory-aware branching benefit accumulates across mode switches, and
    /// VMTF's move-to-front bursts lose focus on theory-propagated variables.
    /// Pure-SAT callers keep the default `true` (cadical parity).
    pub focused_vmtf: bool,
    /// Relevancy in the search: `0` off; `1` on, the assignment completed
    /// before the theories' final check (one decision level a variable);
    /// `2` on, no completion (see `Solver::pick_branch_var`).
    pub relevancy: u8,
    /// Use VMTF (variable move-to-front) as the decision heuristic instead of
    /// VSIDS – cadical's default focused-mode branching. Conflict-involved
    /// variables are moved to the tail of a list; the next decision is the
    /// most-recently-bumped unassigned variable.
    ///
    /// Rephasing (cadical `opts.rephase`): periodically overwrite the saved
    /// phases with one of a fixed schedule of strategies (best / inverted /
    /// flipping / random / original / walk), so a fresh restart explores a
    /// complementary phase region instead of re-deriving the previous trail.
    /// 0 = off, 1 = both stable and focused mode, 2 = stable mode only.
    /// Default 1 (cadical parity).
    pub rephase: u32,
    /// Rephase interval base (cadical `opts.rephaseint`, in conflicts). The
    /// next rephase fires after `rephase_interval × (rephase_count + 1)`
    /// conflicts – an arithmetically growing schedule, matching cadical's
    /// `lim.rephase = conflicts + rephaseint * (rephased.total + 1)`.
    /// Default 1000 (cadical parity).
    pub rephase_interval: u64,
    /// Target phases (cadical `opts.target`): decision polarity falls back to
    /// the *target* phase (a snapshot of the largest conflict-free trail
    /// prefix, refreshed by every backtrack) instead of the saved
    /// phase. 0 = never, 1 = stable mode only, 2 = always. Default 1
    /// (cadical parity).
    pub target: u32,
    /// Enable the local-search "walk" rephase strategy (cadical `opts.walk`).
    /// Default true (cadical parity).
    pub walk: bool,
    /// Allow the walk strategy in focused mode too (cadical
    /// `opts.walknonstable`). Default true (cadical parity).
    pub walk_nonstable: bool,
    /// Relative walk effort in per-mille of the search ticks accumulated since
    /// the last walk (cadical `opts.walkeffort`, default 80 = 8%).
    pub walk_effort: u64,
    /// Pre-walk propagation warmup (cadical `opts.warmup`, default ON there):
    /// before a walk round, decide+propagate to a full assignment IGNORING
    /// conflicts and seed the walk from it – ProbSAT cannot discover
    /// propagation chains, so this gives local search a consistent start.
    /// Default OFF in Nixie pending measurement (see the walk study).
    pub walk_warmup: bool,
    /// Whether restarts reuse the decision trail prefix (Heule/cadical
    /// reuse-trail) instead of backtracking to the root. Default true.
    pub reuse_trail: bool,
    /// Run failed-literal probing as the first step of inprocessing. Default
    /// `false`; every preset sets it (the `config_presets` module), where it
    /// runs only under `enable_inprocessing`; can be disabled to exercise
    /// the other inprocessing passes (pure-literal / subsumption /
    /// strengthening) in isolation.
    pub enable_failed_literal_probing: bool,
    /// Run failed-literal probing with on-the-fly hyper-binary resolution as
    /// part of inprocessing. Default true when inprocessing is on.
    pub enable_hyper_binary_probing: bool,
    /// Try CaDiCaL-style "lucky" pre-solving phase guesses before search
    /// (uniform all-false / all-true, ordered-with-flip, positive/negative
    /// Horn). Default **true**, matching CaDiCaL's `opts.lucky = 1`: the
    /// strategies are soundness-preserving – a doomed guess performs at most a
    /// pure `O(|literals|)` scan or a single-literal-at-a-time probe that
    /// backtracks to the root on failure, so it never perturbs the search
    /// state. Set `false` to disable (e.g. to isolate search-only behaviour).
    pub enable_lucky: bool,
    /// Optional external branching heuristic. When `Some`, called before built-in
    /// VSIDS/LRB/CHB; returning `None` from the heuristic falls back to built-in.
    /// Default: `None` (pure built-in strategy).
    pub external_branching: Option<BoxedBranchingHeuristic>,
    /// Z3 `sat.phase=caching` two-phase SAT/UNSAT search (0 = off, 1 = on,
    /// 2 = matched null). During the SAT phase, decisions use the longest
    /// conflict-free trail prefix instead of CaDiCaL target/saved phases.
    /// Mode 2 keeps the same toggle, copies and number of choices but
    /// complements the sticky polarity – the matched null for this lever.
    pub sat_caching: u8,
    /// The core's experiment switches ([`SatKnobs`]), one row per
    /// `NIXIE_*` variable: the solver reads them here, so two solvers in
    /// one process differ in any switch with no environment change. The
    /// typed default in every construction; a front end that builds the
    /// user's run fills it from the environment with
    /// [`Self::with_env_overrides`] (ADR 0028).
    pub knobs: SatKnobs,
}

impl core::fmt::Debug for SolverConfig {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SolverConfig")
            .field("restart_interval", &self.restart_interval)
            .field("restart_multiplier", &self.restart_multiplier)
            .field("clause_deletion_threshold", &self.clause_deletion_threshold)
            .field("var_decay", &self.var_decay)
            .field("clause_decay", &self.clause_decay)
            .field("random_polarity_prob", &self.random_polarity_prob)
            .field("restart_strategy", &self.restart_strategy)
            .field("enable_lazy_hyper_binary", &self.enable_lazy_hyper_binary)
            .field("use_chb_branching", &self.use_chb_branching)
            .field("use_lrb_branching", &self.use_lrb_branching)
            .field("rephase", &self.rephase)
            .field("rephase_interval", &self.rephase_interval)
            .field("enable_shrink", &self.enable_shrink)
            .field("target", &self.target)
            .field("walk", &self.walk)
            .field("enable_inprocessing", &self.enable_inprocessing)
            .field("inprocessing_interval", &self.inprocessing_interval)
            .field(
                "enable_chronological_backtrack",
                &self.enable_chronological_backtrack,
            )
            .field(
                "chrono_backtrack_threshold",
                &self.chrono_backtrack_threshold,
            )
            .field(
                "external_branching",
                &self
                    .external_branching
                    .as_ref()
                    .map(|_| "<BranchingHeuristic>"),
            )
            .finish()
    }
}

/// Restart strategy
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RestartStrategy {
    /// Luby sequence restarts
    Luby,
    /// Geometric restarts
    Geometric,
    /// Glucose-style dynamic restarts based on LBD
    Glucose,
    /// Local restarts based on LBD trail
    LocalLbd,
}

/// Which rephase strategy produced the current phase array (cadical's
/// `rephased` character). Tracked so [`Solver::update_target_and_best`] can
/// tell whether the recorded best phase predates the rephase that is about to
/// be overwritten (a `best` rephase re-arms `best_assigned` so a fresh best can
/// be found after it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RephaseKind {
    /// All phases set to the initial phase (`O`).
    Original,
    /// All phases set to the inverted initial phase (`I`).
    Inverted,
    /// Every phase flipped in place (`F`).
    Flipping,
    /// All phases re-randomized (`#`).
    Random,
    /// Saved phases overwritten from the best-phase array (`B`).
    Best,
    /// Local search over the saved phases (`W`).
    Walk,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            restart_interval: 100,
            restart_multiplier: 1.5,
            clause_deletion_threshold: 10000,
            var_decay: 0.95,
            clause_decay: 0.999,
            random_polarity_prob: 0.02,
            random_polarity_prob_stable: None,
            // Glucose, not Luby: since the strategy was wired into the
            // stabilized schedule's focused rule (2026-09-16), this default
            // must be the strategy that rule implements (the EMA condition)
            // so the historical default trajectory is preserved bit-for-bit;
            // Luby here would switch focused restarts to the luby cadence.
            restart_strategy: RestartStrategy::Glucose,
            // Off by default: the lazy hyper-binary derivation in
            // `check_hyper_binary_resolution` is not currently sound.  Its learned
            // binaries go straight into the binary implication graph, where they
            // both propagate and act as conflict reasons, so an unimplied one
            // produces a wrong top-level UNSAT on satisfiable input (QF_UF
            // quasigroup `iso_brn*`: enabling it flips `sat` to `unsat`, and a
            // wrong UNSAT can only come from a clause the formula does not
            // entail).  Re-enable once the derivation is proven and tested.
            enable_lazy_hyper_binary: false,
            use_chb_branching: false,
            use_lrb_branching: false,
            enable_inprocessing: false,
            enable_equiv_substitution: false,
            enable_gate_congruence: true,
            enable_bve: false,
            enable_sbva: false,
            enable_mid_bva: false,
            mid_bva_null: false,
            enable_mid_andgate: false,
            mid_andgate_null: false,
            inprocessing_interval: 5000,
            elim_interval: 2000,
            enable_chronological_backtrack: true,
            chrono_always: false,
            chrono_reuse: false,
            restart_maxgap: None,
            restart_drought_maxgap: None,
            chrono_reuse_after: 0,
            chrono_backtrack_threshold: 100,
            luby_cap: 64,
            enable_stabilize: true,
            enable_shrink: true,
            presearch_collapse: false,
            els_presearch: false,
            enable_factoring: false,
            enable_xor_reasoning: false,
            stabilize_base: 5000,
            focused_luby_cap: 16,
            use_vmtf: true,
            focused_vmtf: true,
            relevancy: 0,
            rephase: 1,
            rephase_interval: 1000,
            target: 1,
            walk: true,
            walk_nonstable: true,
            walk_effort: 80,
            walk_warmup: false,
            reuse_trail: true,
            // Off by default: BOTH probing passes previously had a proven
            // false-UNSAT on satisfiable input (`circuit_48in64out_with_700gates…cnf`,
            // CaDiCaL model verified): running *either* pass alone (everything
            // else disabled) answered `unsat` on that SATISFIABLE file.  Root
            // cause identified and fixed (2026-08 SAT soundness sweep): the
            // probes propagate through the corrupted second-watch placement
            // `learn_clause` used to leave in stored clauses (see the
            // watch-position fix in `learn.rs` / the regression tests in
            // `tests/watch_position_soundness.rs`); with that fixed, probing
            // solves that same file `sat` in seconds.  They stay gated behind
            // `enable_inprocessing` (still off in every preset) until the
            // separate `inprocess()` watch-rebuild unsoundness is fixed.  The
            // sound pre-search combination is lucky phases + inprocessing
            // (subsumption round + vivification), which solves
            // `mrpp_4x4#12_12` in ~5 ms / 335 conflicts.
            enable_failed_literal_probing: false,
            enable_hyper_binary_probing: false,
            enable_lucky: true,
            external_branching: None,
            sat_caching: 0,
            knobs: SatKnobs::default(),
        }
    }
}

/// Statistics for the solver
#[derive(Debug, Default, Clone)]
pub struct SolverStats {
    /// Diagnostic BCP events; never used for scheduling or solver decisions.
    #[cfg(feature = "bcp-work")]
    pub propagation_work: PropagationWork,
    /// Number of decisions made
    pub decisions: u64,
    /// Number of propagations
    pub propagations: u64,
    /// Propagations dequeued while the trail sits at decision level 0 –
    /// the root facts' implications, which an incremental session pays
    /// again at every check that re-derives them (issue #102's counter).
    pub root_propagations: u64,
    /// Propagations performed *inside inprocessing* (vivification, XOR
    /// reasoning) – kept separate from `propagations` (search BCP) so
    /// cross-solver props/conflict comparisons stay honest: kissat reports
    /// search-only counters, and blending the two inflated nixie's
    /// measured props/conflict by the whole inprocessing share.
    pub propagations_inprocessing: u64,
    /// Wall nanoseconds inside inprocessing rounds (search keeps the rest).
    pub inprocessing_ns: u64,
    /// Number of conflicts
    pub conflicts: u64,
    /// Number of restarts
    pub restarts: u64,
    /// Conflicts of a second SAT solver embedded in a theory – the
    /// bit-vector engine's, which alone searches a bit-vector goal on the
    /// lazy route and the eager dispatch – summed over its solves by its
    /// owner and carried beside this solver's counters so that one record
    /// reports a whole run's search.
    /// Zero for a plain solve, and for every solver that owns no engine.
    pub embedded_conflicts: u64,
    /// `embedded_conflicts`' decisions.
    pub embedded_decisions: u64,
    /// `embedded_conflicts`' propagations.
    pub embedded_propagations: u64,
    /// `embedded_conflicts`' restarts.
    pub embedded_restarts: u64,
    /// Number of learned clauses
    pub learned_clauses: u64,
    /// Number of deleted clauses
    pub deleted_clauses: u64,
    /// Number of binary clauses learned
    pub binary_clauses: u64,
    /// Number of unit clauses learned
    pub unit_clauses: u64,
    /// Theory propagations applied (literals the CDCL(T) layer forced from
    /// theory consequences, e.g. LP bound propagation).  Kept on the SAT
    /// stats struct so the CLI/`STATS` line reports it next to the search
    /// counters; the solver's `SolverStatistics::theory_propagations`
    /// upstreams into this on read.
    pub theory_propagations: u64,
    /// Number of variables eliminated by equivalent-literal substitution.
    pub substitutions: u64,
    /// Clauses retired by gate-modulo forward subsumption inside the
    /// equivalence-closure round (`gate_subsume.rs`; the kissat
    /// `forward_subsume_matching_clauses` port).
    pub gate_subsumed: u64,
    /// Literal equivalences the gate-congruence closure derived (two outputs
    /// of one right-hand side, after rewriting).
    pub congruence_merges: u64,
    /// Level-0 units the gate-congruence closure derived (a gate that became
    /// degenerate, or a value crossing a merge).
    pub congruence_units: u64,
    /// Entailed clauses the gate-congruence closure added.
    pub congruence_clauses: u64,
    /// Number of variables eliminated by bounded variable elimination (BVE).
    pub bve_eliminated: u64,
    /// Number of auxiliary variables introduced by (mid-search) structured
    /// BVA – each merges a `k ≥ 2` clause group sharing a common literal
    /// set (`solver/bva.rs`).
    pub bva_introduced: u64,
    /// Auxiliary hub variables introduced by the kissat `factor.c` port
    /// (quotient chains; `solver/factor.rs`).
    pub factor_introduced: u64,
    /// Kitten (embedded sub-solver) ticks consumed by sweep rounds – the
    /// budget currency of the sweep port (kissat `kitten_ticks`).
    /// Deterministic work counter, never wall clock.
    pub kitten_ticks: u64,
    /// Total kitten solves across sweep rounds (kissat `kitten_solved`).
    pub kitten_solved: u64,
    /// Sweep rounds run (kissat `stats.sweep`).
    pub sweep_rounds: u64,
    /// Variables swept (environments built and solved).
    pub sweep_variables: u64,
    /// Variables whose environment solved/tested before the budget died
    /// (kissat `swept`).
    pub sweep_swept: u64,
    /// Equivalences proved by the sweep (kissat `sweep_equivalences`).
    pub sweep_equivalences: u64,
    /// Definition-extraction attempts in the eliminator
    /// (kissat `definitions_checked`).
    pub definitions_checked: u64,
    /// Functional definitions proved by the embedded sub-solver
    /// (kissat `definitions_extracted`).
    pub definitions_extracted: u64,
    /// One-sided definition cores that yielded a forced unit
    /// (kissat `definition_units`).
    pub definition_units: u64,
    /// Variables eliminated through a proved definition (gate-aware
    /// resolvents instead of the full cross product).
    pub definition_eliminated: u64,
    /// Backbone units assigned by the sweep (kissat `sweep_units`).
    pub sweep_units: u64,
    /// kitten assumption solves under the sweep (kissat `sweep_solved`).
    pub sweep_solved: u64,
    /// kitten assumption solves that returned SAT (candidate refuted).
    pub sweep_sat: u64,
    /// kitten assumption solves that returned UNSAT (candidate proved).
    pub sweep_unsat: u64,
    /// Total environment variables across swept variables (kissat
    /// `sweep_environment`).
    pub sweep_environment: u64,
    /// Total environment clauses encoded (kissat `sweep_clauses`).
    pub sweep_environment_clauses: u64,
    /// Sum of environment depths reached (kissat `sweep_depth`).
    pub sweep_depth: u64,
    /// Larger core lemmas dropped (proof-side only in kissat; proofs are
    /// gated off in this port).
    pub sweep_lemmas_dropped: u64,
    /// Backbone-candidate flip attempts (kissat `sweep_flip_backbone`).
    pub sweep_flip_backbone: u64,
    /// Backbone-candidate flips that succeeded (model surgery replaced a
    /// solve; kissat `sweep_flipped_backbone`).
    pub sweep_flipped_backbone: u64,
    /// Backbone candidates already root-fixed in kitten
    /// (kissat `sweep_fixed_backbone`).
    pub sweep_fixed_backbone: u64,
    /// Backbone test solves by outcome (kissat `sweep_{sat,unsat,unknown}_backbone`).
    pub sweep_sat_backbone: u64,
    /// See [`Self::sweep_sat_backbone`].
    pub sweep_unsat_backbone: u64,
    /// See [`Self::sweep_sat_backbone`].
    pub sweep_unknown_backbone: u64,
    /// Equivalence-candidate flip attempts (kissat `sweep_flip_equivalences`).
    pub sweep_flip_equivalences: u64,
    /// Successful equivalence-candidate flips
    /// (kissat `sweep_flipped_equivalences`).
    pub sweep_flipped_equivalences: u64,
    /// Equivalence test solves by outcome
    /// (kissat `sweep_{sat,unsat,unknown}_equivalences`).
    pub sweep_sat_equivalences: u64,
    /// See [`Self::sweep_sat_equivalences`].
    pub sweep_unsat_equivalences: u64,
    /// See [`Self::sweep_sat_equivalences`].
    pub sweep_unknown_equivalences: u64,
    /// Clauses rewritten by the factor port (dividers + quotients added;
    /// the deleted chain clauses are counted separately below).
    pub factor_clauses_rewritten: u64,
    /// Cumulative factor scan-work ticks (the pass's budget currency;
    /// kissat `factor_ticks`).
    pub factor_ticks: u64,
    /// Completed factor passes (kissat `factorizations`).
    pub factor_passes: u64,
    /// Number of clauses removed by forward subsumption.
    pub subsumed_removed: u64,
    /// Number of literals removed by BIG-based self-subsumption.
    pub self_subsumed: u64,
    /// Total LBD of learned clauses
    pub total_lbd: u64,
    /// Number of clause minimizations
    pub minimizations: u64,
    /// Literals removed by minimization
    pub literals_removed: u64,
    /// Number of chronological backtracks
    pub chrono_backtracks: u64,
    /// Number of non-chronological backtracks
    pub non_chrono_backtracks: u64,
    /// Clause-arena compactions performed (arena garbage collection;
    /// see `Solver::compact_clause_arena_if_due`).
    pub arena_compactions: u64,
    /// Number of CaDiCaL-style "lucky" pre-solving attempts (see `lucky_phases`).
    pub lucky_tried: u64,
    /// Number of "lucky" attempts that produced a model without search.
    pub lucky_succeeded: u64,
    /// Conflicts accumulated while in stable mode (cadical
    /// `stats.stabconflicts`); drives the stable-only rephase schedule
    /// (`rephase == 2`).
    pub stable_conflicts: u64,
    /// Restarts that fired while in stable mode (cadical
    /// `stats.restartstable`) – the reluctant-doubling restarts.
    pub restarts_stable: u64,
    /// Restarts that reused a non-empty decision prefix (cadical
    /// `stats.reused`).
    pub reused_trails: u64,
    /// Total decision levels kept by reuse-trail restarts (cadical
    /// `stats.reusedlevels`).
    pub reused_levels: u64,
    /// Learned literals removed by block-UIP clause shrinking (cadical
    /// `stats.shrunken`).
    pub shrunken: u64,
    /// Antecedent clauses rewritten in place by analyze-time OTFS
    /// (`NIXIE_OTFS`; cadical `stats.otfs.strengthened`) – the pivot literal
    /// plus level-0-falsified literals dropped when the accumulated
    /// resolvent is smaller than the antecedent.
    pub otfs_strengthened: u64,
    /// Original conflict clauses deleted by the OTFS `resolved == 1`
    /// subsumption (cadical `stats.otfs.subsumed`).
    pub otfs_subsumed: u64,
    /// Eager-subsumption candidate visits (`NIXIE_EAGER_SUB`; cadical
    /// `stats.eagertried`): learned clauses probed by the newest-first
    /// walk after each conflict.
    pub eager_sub_tried: u64,
    /// Learned clauses retired by eager subsumption (cadical
    /// `stats.eagersub`).
    pub eager_sub_removed: u64,
    /// Structural AND-gates recognized during elimination
    /// (`NIXIE_AND_GATES`; cadical `stats.elimgates`).
    pub and_gates_found: u64,
    /// Variables eliminated through the gate-aware bounded resolution
    /// (a×a products skipped; cadical `stats.elimsubst` analogue).
    pub and_gate_eliminated: u64,
    /// Learned literals removed by the minimizer fallback inside shrinking
    /// (cadical `stats.minishrunken`).
    pub minishrunken: u64,
    /// Rephasing counters (cadical `stats.rephased`).
    pub rephased: RephaseCounters,
    /// Local-search walk counters (cadical `stats.walk`).
    pub walk: WalkCounters,
}

/// Per-strategy rephase counters (cadical `stats.rephased`).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct RephaseCounters {
    /// Total rephases performed.
    pub total: u64,
    /// `original` strateg ies: all phases set to the initial phase.
    pub original: u64,
    /// `inverted` strategies: all phases set to the inverted initial phase.
    pub inverted: u64,
    /// `flipping` strategies: every phase flipped in place.
    pub flipped: u64,
    /// `random` strategies: all phases re-randomized.
    pub random: u64,
    /// `best` strategies: saved phases overwritten by the best-phase array.
    pub best: u64,
    /// `walk` strategies: ProbSAT local search over the saved phases.
    pub walk: u64,
}

/// Local-search walk counters (cadical `stats.walk`).
#[derive(Debug, Default, Clone, Copy)]
pub struct WalkCounters {
    /// Number of walks performed.
    pub count: u64,
    /// Number of variable flips across all walks.
    pub flips: u64,
    /// Best (smallest) number of broken clauses ever reached (global).
    pub minimum: u64,
    /// Broken-clause counter accumulated per flip (cadical
    /// `stats.walk.broken`); proxy for flip quality.
    pub broken: u64,
    /// Ticks consumed by walks.
    pub ticks: u64,
    /// Pre-walk propagation warmups performed (cadical `stats.warmup.count`).
    pub warmups: u64,
    /// Conflicts ignored during warmup passes (cadical
    /// `stats.warmup.conflicts`).
    pub warmup_conflicts: u64,
}

/// What a search shows its poll hook at each call ([`Solver::set_poll`]).
#[derive(Debug, Clone, Copy)]
pub struct SearchProgress<'a> {
    /// The search's counters as of this poll.
    pub stats: &'a SolverStats,
    /// The decision level the trail sits at.
    pub decision_level: u32,
}

/// A hook the search calls while it runs ([`Solver::set_poll`]).
///
/// It is given the search's counters and decision level, and it may block: a
/// caller implements a pause by waiting inside the hook until it is told to
/// go on. Returning `true` ends the search with [`SolverResult::Unknown`],
/// exactly as a raised interrupt flag does – never a wrong verdict.
///
/// It is called from the solver's own thread, with the search at a standstill
/// behind it, so it must not touch the [`Solver`] it watches.
#[derive(Clone)]
pub struct SearchPoll(Arc<Box<dyn Fn(&SearchProgress<'_>) -> bool + Send + Sync>>);

impl SearchPoll {
    /// Wrap `hook`.
    ///
    /// The erasure happens on the box, the way [`boxed_heuristic`]'s does:
    /// the `no_std` build's `Arc` does not perform an unsized coercion itself.
    #[must_use]
    pub fn new<F>(hook: F) -> Self
    where
        F: Fn(&SearchProgress<'_>) -> bool + Send + Sync + 'static,
    {
        Self(Arc::new(Box::new(hook)))
    }

    /// Call the hook.
    pub(crate) fn call(&self, progress: &SearchProgress<'_>) -> bool {
        (self.0.as_ref())(progress)
    }
}

impl core::fmt::Debug for SearchPoll {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SearchPoll")
    }
}

impl SolverStats {
    /// Get average LBD of learned clauses
    #[must_use]
    pub fn avg_lbd(&self) -> f64 {
        if self.learned_clauses == 0 {
            0.0
        } else {
            self.total_lbd as f64 / self.learned_clauses as f64
        }
    }

    /// Get average decisions per conflict
    #[must_use]
    pub(crate) fn avg_decisions_per_conflict(&self) -> f64 {
        if self.conflicts == 0 {
            0.0
        } else {
            self.decisions as f64 / self.conflicts as f64
        }
    }

    /// Get propagations per conflict
    #[must_use]
    pub(crate) fn propagations_per_conflict(&self) -> f64 {
        if self.conflicts == 0 {
            0.0
        } else {
            self.propagations as f64 / self.conflicts as f64
        }
    }

    /// Get clause deletion ratio
    #[must_use]
    pub(crate) fn deletion_ratio(&self) -> f64 {
        if self.learned_clauses == 0 {
            0.0
        } else {
            self.deleted_clauses as f64 / self.learned_clauses as f64
        }
    }

    /// Get chronological backtrack ratio
    #[must_use]
    pub(crate) fn chrono_backtrack_ratio(&self) -> f64 {
        let total = self.chrono_backtracks + self.non_chrono_backtracks;
        if total == 0 {
            0.0
        } else {
            self.chrono_backtracks as f64 / total as f64
        }
    }
}
/// The statistics as [`core::fmt::Display`] renders them, for a caller that
/// wants them on stdout: `tracing::info!("{stats}")`. The library itself writes
/// to no stream (issue #56).
impl core::fmt::Display for SolverStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        writeln!(f, "========== Solver Statistics ==========")?;
        writeln!(f, "Decisions:              {:>12}", self.decisions)?;
        writeln!(f, "Propagations:           {:>12}", self.propagations)?;
        writeln!(
            f,
            "  (inprocessing):       {:>12}",
            self.propagations_inprocessing
        )?;
        writeln!(f, "Conflicts:              {:>12}", self.conflicts)?;
        writeln!(f, "Restarts:               {:>12}", self.restarts)?;
        writeln!(f, "Learned clauses:        {:>12}", self.learned_clauses)?;
        writeln!(f, "  - Unit clauses:       {:>12}", self.unit_clauses)?;
        writeln!(f, "  - Binary clauses:     {:>12}", self.binary_clauses)?;
        writeln!(f, "Deleted clauses:        {:>12}", self.deleted_clauses)?;
        writeln!(f, "Minimizations:          {:>12}", self.minimizations)?;
        writeln!(f, "Literals removed:       {:>12}", self.literals_removed)?;
        writeln!(f, "Chrono backtracks:      {:>12}", self.chrono_backtracks)?;
        writeln!(
            f,
            "Non-chrono backtracks:  {:>12}",
            self.non_chrono_backtracks
        )?;
        writeln!(f, "Arena compactions:      {:>12}", self.arena_compactions)?;
        writeln!(f, "Rephases:               {:>12}", self.rephased.total)?;
        writeln!(
            f,
            "  original/inverted:    {:>5}/{:<8}",
            self.rephased.original, self.rephased.inverted
        )?;
        writeln!(
            f,
            "  flipping/random:      {:>5}/{:<8}",
            self.rephased.flipped, self.rephased.random
        )?;
        writeln!(
            f,
            "  best/walk:            {:>5}/{:<8}",
            self.rephased.best, self.rephased.walk
        )?;
        writeln!(f, "Walks:                  {:>12}", self.walk.count)?;
        writeln!(f, "Walk flips:             {:>12}", self.walk.flips)?;
        writeln!(f, "---------------------------------------")?;
        writeln!(f, "Avg LBD:                {:>12.2}", self.avg_lbd())?;
        writeln!(
            f,
            "Avg decisions/conflict: {:>12.2}",
            self.avg_decisions_per_conflict()
        )?;
        writeln!(
            f,
            "Propagations/conflict:  {:>12.2}",
            self.propagations_per_conflict()
        )?;
        writeln!(
            f,
            "Deletion ratio:         {:>12.2}%",
            self.deletion_ratio() * 100.0
        )?;
        writeln!(
            f,
            "Chrono backtrack ratio: {:>12.2}%",
            self.chrono_backtrack_ratio() * 100.0
        )?;
        writeln!(f, "=======================================")?;
        Ok(())
    }
}

/// Search-state memory composition (see [`Solver::memory_composition`]).
#[derive(Debug, Clone, Copy)]
pub struct MemoryComposition {
    /// Clause-arena live region (bytes).
    pub arena_used_bytes: usize,
    /// Clause-arena allocation capacity (bytes).
    pub arena_capacity_bytes: usize,
    /// Arena bytes in deleted-but-uncompacted slots.
    pub arena_wasted_bytes: usize,
    /// The dense id→ref table (4 bytes per clause ever allocated).
    pub refs_bytes: usize,
    /// Watch-list live watcher bytes.
    pub watch_bytes: usize,
    /// Watch-list capacity (doubling overshoot) bytes.
    pub watch_capacity_bytes: usize,
    /// Scratch allocation for delayed long-watch moves.
    pub watch_move_capacity_bytes: usize,
    /// Binary implication graph live edge bytes (8 per edge).
    pub big_edge_bytes: usize,
    /// Binary implication graph capacity bytes.
    pub big_capacity_bytes: usize,
    /// Arena compactions performed.
    pub arena_compactions: u64,
}

/// Soundness error from reintroducing a variable the inprocessing toolkit
/// (bounded variable elimination) already eliminated: its defining clauses
/// were resolved away, so there is no sound on-demand rewrite the way
/// equivalent-literal substitution has. ELS-substituted variables are
/// rewritten through the substitution map instead and never produce this.
///
/// Ported from v0.3.2's gatekeeper fix. main's BVE eliminates no variables
/// under its sound literal-count bound, so this is currently unreachable in
/// practice; it exists for correctness and to keep the contract honest.
#[derive(Debug, Clone)]
pub enum SolverError {
    /// A later `add_clause` or assumption named a BVE-eliminated variable.
    EliminatedVariableReintroduction {
        /// The variable a later clause or assumption tried to reintroduce.
        var: Var,
    },
}

/// Which branching strategy supplied the variable returned by the most
/// recent [`Solver::pick_branch_var`]. Recorded so a decision tracer (see
/// `Solver::trace_decision`, gated on `NIXIE_TRACE_DECISIONS`) can report the
/// source alongside each decision – the key diagnostic for whether any
/// theory-aware path is actually steering the search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BranchSource {
    /// `domain_priority` finite-domain table-index equalities.
    Domain,
    /// `config.external_branching` heuristic (the `branch_priority` queue).
    External,
    /// Learning-rate branching.
    Lrb,
    /// Conflict-history branching.
    Chb,
    /// VMTF move-to-front queue (cadical focused mode).
    Vmtf,
    /// VSIDS / EVSIDS heap (cadical stable mode).
    Vsids,
    /// Exhausted-heap linear scan fallback.
    Fallback,
}

/// State restored when one user assertion scope is removed. Keep the clause
/// ownership, trail prefix, and pre-existing contradiction in one snapshot.
#[derive(Debug, Default)]
pub(super) struct AssertionScope {
    trail_size: usize,
    trivially_unsat: bool,
    clause_ids: Vec<ClauseId>,
}

/// CDCL SAT Solver
#[derive(Debug)]
pub struct Solver {
    /// Configuration
    pub(super) config: SolverConfig,
    /// A prior `add_clause`/assumption reintroduced a BVE-eliminated variable
    /// (see [`SolverError`]); once set, `solve*` answers `Unknown` rather
    /// than risk a wrong `Sat`/`Unsat`. Read via [`Solver::error`].
    pub(super) fatal_error: Option<SolverError>,
    /// Number of variables
    pub(super) num_vars: usize,
    /// Clause database
    pub(super) clauses: ClauseDatabase,
    /// Assignment trail
    pub(super) trail: Trail,
    /// Watch lists
    pub(super) watches: WatchLists,
    /// Measurement and differential-test probes of the propagation kernels.
    pub(super) probes: state::Probes,

    /// VSIDS branching heuristic
    pub(super) vsids: VSIDS,
    /// Saved, best and target phases, rephasing and the SAT-caching schedule.
    pub(super) phases: state::Phases,
    /// VMTF move-to-front decision queue (cadical focused-mode branching).
    pub(super) vmtf: VMTF,
    /// CHB branching heuristic
    pub(super) chb: CHB,
    /// LRB branching heuristic
    pub(super) lrb: LRB,
    /// Statistics
    pub(super) stats: SolverStats,
    /// Conflict analysis: the learnt clause under construction, its marks, minimization and shrinking.
    pub(super) analysis: state::Analysis,
    /// What bounds or interrupts a solve, and the per-solver overrides of process knobs.
    pub(super) control: state::Control,
    /// The in-processing schedule, its budgets and diagnostics, probing and transitive reduction.
    pub(super) inproc: state::Inprocessing,
    /// Restarts and mode switching: glue averages, stabilization and the tiered schedule.
    pub(super) restarts: state::Restarts,
    /// Assertion scope snapshots for incremental solving.
    pub(super) assertion_levels: Vec<AssertionScope>,
    /// Assertion scopes' and attached theories' bookkeeping.
    pub(super) incr: state::Incremental,
    /// Model (if sat)
    pub(super) model: Vec<LBool>,
    /// Whether formula is trivially unsatisfiable
    pub(super) trivially_unsat: bool,
    /// Learned-clause database reduction.
    pub(super) reduction: state::Reduction,
    /// Binary implication graph for fast binary clause propagation
    pub(super) binary_graph: BinaryImplicationGraph,
    /// Subsumption, equivalence, factoring and sweeping: their dirty sets, scratch and schedules.
    pub(super) simp: state::Simplifiers,
    /// What eliminated or substituted variables need to rebuild a model: the extension stack and its marks.
    pub(super) recon: state::Reconstruction,
    /// The elimination's own state – counters, the round's bookkeeping and the
    /// resolution budget – owned here and touched by `solver::eliminate`
    /// alone (ADR 0029).
    pub(super) elim: EliminationState,
    /// Proof dispatcher (`class Proof`). When `Some`, every proof event the
    /// CDCL loop / inprocessing emits (learned/original/deleted clause, empty
    /// clause, in-place strengthen/flush) is fanned out to the attached
    /// tracers ([`crate::proof::DratTracer`] and/or [`crate::proof::LratTracer`]).
    /// `None` (the default) means no proof is produced and every proof hook is a
    /// no-op, so proof logging costs nothing when unused.
    pub(super) proof: Option<crate::proof::Proof>,
    /// `true` once an LRAT tracer (or any antecedent-requiring tracer) is
    /// connected. Drives clause-id bookkeeping (`clause_lrat_id`,
    /// `unit_clauses_idx`) and RUP-chain assembly in conflict analysis. DRAT-only
    /// proofs leave this `false` – DRAT needs neither ids nor chains.
    pub(super) lrat: bool,
    /// The LRAT proof's clause identifiers and the antecedent chains under construction.
    pub(super) lrat_ids: state::LratIds,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

/// The seed a configuration naming none searches with: the state
/// [`Solver::with_config`] gives the random stream when
/// [`SatKnobs::rng_seed`] is unset, so `NIXIE_SAT_SEED=<this value>` is the
/// unseeded trajectory written out – xorshift64's own historical start.
pub const DEFAULT_RNG_SEED: u64 = 0x853c_49e6_748f_ea9b;

impl Solver {
    /// Create a new solver
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(SolverConfig::default())
    }

    /// Create a new solver with configuration.
    ///
    /// Reads no environment: the configuration is the solver's (ADR 0028).
    /// The process's experiment overrides of the SAT configuration are
    /// [`SatEnvOverrides`], applied by whoever builds the configuration for
    /// the user's run ([`SolverConfig::with_env_overrides`]).
    ///
    /// The configuration's seed ([`SatKnobs::rng_seed`]) is the random
    /// stream's from the first solve, as [`Self::set_rng_seed`] would set
    /// it; a configuration naming none searches [`DEFAULT_RNG_SEED`].
    #[must_use]
    pub fn with_config(config: SolverConfig) -> Self {
        let chrono_enabled = config.enable_chronological_backtrack;
        let chrono_threshold = config.chrono_backtrack_threshold;
        let chrono_always = config.chrono_always;
        let _stabilize_base = config.stabilize_base;
        let elim_interval = config.elim_interval;
        // The random stream's seed is the configuration's (ADR 0028), the
        // row every front end carries into the core it builds.
        let rng_seed = config.knobs.rng_seed.unwrap_or(DEFAULT_RNG_SEED);
        // The watch-list representation and the scan's probe snapshot are
        // chosen at construction from the configuration's knobs (ADR 0028).
        let csr_mode = CsrMode::from_knobs(&config.knobs);
        let scan_probes = crate::solver::propagate::list_kernel::ScanProbes::new(&config.knobs);
        // Relevancy dates a deferral by the watches placed since (the
        // mode's own bookkeeping; nothing is written under the plain search).
        let track_touches = config.relevancy != 0;

        Self {
            restarts: state::Restarts {
                restart_threshold: config.restart_interval,
                luby_index: 0,
                stable: false,
                stabphases: 0,

                glue_current: GlueAverages::new(),
                last_restart_conflict: 0,
                restart_gap_ema: 100.0,
                glue_null_pos: 0,
                dec_conf_ema: 2.0,
                dec_conf_last_decisions: 0,
                restart_gap_ring: [100.0; 8],
                restart_gap_ema_null: 100.0,
                glue_saved: GlueAverages::new(),
                reluctant: Reluctant::default(),
                ticks_focused: 0,
                ticks_stable: 0,
                lim_restart: 0,
                tiered_switched: 0,
                tiered_lim_conflicts: 0,
                tiered_lim_ticks: 0,
                tiered_phase_entry_ticks: 0,
                tiered_focused_restart_limit: 0,
                tiered_policy_stable: false,
                lim_stabilize: 0,
                stab_inc: 0,
                stab_last_ticks: 0,
                stab_null_pending: Vec::new(),
                recent_lbd_sum: 0,
                recent_lbd_count: 0,
                lbd_ema_fast: 0.0,
                lbd_ema_slow: 0.0,
                global_lbd_sum: 0,
                global_lbd_count: 0,
                conflicts_since_local_restart: 0,
            },
            config,
            fatal_error: None,
            lrat_ids: state::LratIds {
                lrat_finalized: false,
                pending_parse_unit_flushes: Vec::new(),
                clause_id: 0,
                clause_lrat_id: Vec::new(),
                unit_clauses_idx: Vec::new(),
                lrat_chain: Vec::new(),
                unit_chain: Vec::new(),
                mini_chain: Vec::new(),
                unit_analyzed: Vec::new(),
                lrat_flags: Vec::new(),
                lrat_minimized: Vec::new(),
            },
            num_vars: 0,
            clauses: ClauseDatabase::new(),
            trail: Trail::new(0),
            watches: {
                #[allow(unused_mut, reason = "mutated only under relevancy")]
                let mut watches = WatchLists::with_csr_mode(0, csr_mode);
                watches.set_touch_tracking(track_touches);
                watches
            },
            probes: state::Probes {
                #[cfg(test)]
                propagate_legacy_oracle: false,
                #[cfg(feature = "bcp-groups")]
                watch_group_stats: None,
                #[cfg(feature = "bcp-regions")]
                region_stats: crate::region_stats::parity_collector(),
                #[cfg(feature = "clause-traffic")]
                clause_traffic: crate::clause_traffic::parity_collector(),
                scan_probes,
                #[cfg(test)]
                subsume_database_oracle: false,
            },
            vsids: VSIDS::new(0),
            phases: state::Phases {
                domain_priority: Vec::new(),
                last_branch_source: BranchSource::Fallback,
                relevancy_irrel_epoch: Vec::new(),
                relevancy_deferred: Vec::new(),
                relevancy_always: Vec::new(),
                relevancy_occurs: Vec::new(),
                trichotomy_eq: Vec::new(),
                phase: Vec::new(),
                deterministic_phase: Vec::new(),
                best_phase: Vec::new(),
                target_phase: Vec::new(),
                sat_caching_phase: Vec::new(),
                sat_caching_sat_phase: false,
                sat_caching_phase_counter: 0,
                sat_caching_next_toggle: 400,
                sat_caching_unsat_budget: 400,
                sat_caching_sat_budget: 400,
                sat_caching_best_size: 0,
                sat_caching_trail_avg: 0.0,
                target_assigned: 0,
                best_assigned: 0,
                no_conflict_until: 0,
                rephased: None,
                last_rephase_conflicts: 0,
                lim_rephase: 0,
                rephase_rounds: [0, 0],
                last_walk_ticks: 0,
                rng_state: rng_seed,
                rng_seed,
                rephase_skipped: false,
            },
            vmtf: VMTF::new(0),
            chb: CHB::new(0),
            lrb: LRB::new(0),
            stats: SolverStats::default(),
            analysis: state::Analysis {
                otfs_analyzed: SmallVec::new(),
                learnt: SmallVec::new(),
                seen: Vec::new(),
                level_marks: Vec::new(),
                lbd_mark: 0,
                cadical_used: Vec::new(),
                kissat_used_hist: [[0; 32]; 2],
                chrono_backtrack: {
                    let mut cb = ChronoBacktrack::new(chrono_enabled, chrono_threshold);
                    cb.set_always(chrono_always);
                    cb
                },
                clause_bump_increment: 1.0,
                seen_level_count: Vec::new(),
                shrink_trace: (0, 0, 0, 0, 0, 0, 0, 0),
                shrink_summary: Vec::new(),
                shrink_epoch: 0,
                shrink_active_epoch: None,
                shrink_fail_low: 0,
                shrink_fail_above: 0,
                mini_reject_no_reason: 0,
                mini_reject_poison: 0,
                mini_reject_conflict_level: 0,
                mini_reject_knuth: 0,
                mini_reject_early_abort: 0,
                seen_level_trail: Vec::new(),
                seen_levels: Vec::new(),
                analysis_walk_glue: 0,
                analysis_walk_glue_prev: 0,
                current_conflict_level: 0,
                mini_theory_cache: Vec::new(),
                mini_theory_index: FxHashMap::default(),
            },
            control: state::Control {
                propagate_step_limit: None,
                propagate_aborted: false,
                interrupt: None,
                own_flag: None,
                max_conflicts: None,
                max_decisions: None,
                deadline: None,
                deadline_poll_countdown: 0,
                poll: None,
                poll_countdown: 0,
            },
            inproc: state::Inprocessing {
                diag_fresh_from: 0,
                diag_sub_old: 0,
                diag_sub_fresh: 0,
                conflicts_since_inprocessing: 0,
                inproc_diag_props: [0; 5],
                inproc_diag_wall: [0; 5],
                inproc_rounds_done: 0,
                inproc_search_props_mark: 0,
                inproc_window_ring: [0, 0],
                inproc_round_props_total: 0,
                inproc_budgets: InprocBudgets::legacy(),
                inproc_diag: [0; 8],
                clause_transred_checked: Vec::new(),
                clause_hyper: Vec::new(),
                probe_propfixed: Vec::new(),
                elim_probes_done: 0,
                lim_inprobe: INPROBE_INIT_LIMIT,
                lim_inprobe_inited: false,
                last_probe_units: 0,
            },
            assertion_levels: vec![AssertionScope::default()],
            incr: state::Incremental {
                root_units: Vec::new(),
                ever_pushed: false,
                deferred_big_attach: false,
                deferred_watch_attach: false,
                xor_search: None,
                real_theory_attached: false,
                assumptions_active: false,
                theory_prop_reasons: FxHashMap::default(),
                theory_reason_clauses: 0,
            },
            model: Vec::new(),
            trivially_unsat: false,
            reduction: state::Reduction {
                learned_clause_ids: Vec::new(),
                conflicts_since_deletion: 0,
                last_sweep_fixed: 0,
                cadical_reduce_next: 300,
                cadical_reductions: 0,
                memory_optimizer: MemoryOptimizer::new(),
            },
            binary_graph: BinaryImplicationGraph::new(0),
            simp: state::Simplifiers {
                subsume_scratch: SubsumeScratch::default(),
                equiv_scratch: EquivScratch::default(),
                retract_scratch: RetractScratch::default(),
                equiv_epoch: 0,
                subsume_dirty: Vec::new(),
                factor_dirty: Vec::new(),
                factor_marked_total: 0,
                factor_marked_watermark: 0,
                subsume_rounds_done: 0,
                subsume_dirty_list: Vec::new(),
                sweep_schedule: Vec::new(),
                sweep_incomplete_flags: Vec::new(),
                sweep_incomplete: false,
                sweep_completed: 0,
                theory_ever_attached: false,
                sweep_presearch_done: false,
                sweep_delay_count: 0,
                sweep_delay_current: 0,
            },
            recon: state::Reconstruction {
                frozen_vars: FxHashSet::default(),
                theory_vars_frozen: false,
                pure_literal_reconstruction: Vec::new(),
                pure_deleted_clauses: Vec::new(),
                ext_rementioned: FxHashSet::default(),
                equiv_substitution: Vec::new(),
                bve_def: Vec::new(),
                bve_order: Vec::new(),
                ext_stack: Vec::new(),
                elim_mark: Vec::new(),
                elim_mark_count: 0,
                lim_elim: elim_interval,
                elim_finished: false,
                fold_orig_at_entry: 0,
                fold_retired: 0,
                elim_var_flag: Vec::new(),
                did_equiv_subst: false,
                equiv_subst_inited: false,
            },
            elim: EliminationState::new(),
            proof: None,
            lrat: false,
        }
    }

    /// Returns `true` when LRAT (antecedent) proof logging is enabled.
    #[must_use]
    pub fn lrat_proof_enabled(&self) -> bool {
        self.lrat
    }

    /// Decay clause activity the MiniSat way: grow the per-conflict bump
    /// increment (so recently-useful clauses dominate) instead of multiplying
    /// every clause's activity on every conflict. Rescale only when the
    /// increment approaches the f64 range limit – a rare O(n) pass that
    /// replaces what was an O(n) pass *every* conflict (a top flamegraph
    /// hotspot). The only active consumer of clause activity is
    /// `reduce_clause_database`, which ranks clauses relatively, so the
    /// implicit decay preserves correctness.
    pub(super) fn decay_clause_activity(&mut self) {
        self.analysis.clause_bump_increment /= self.config.clause_decay;
        if self.analysis.clause_bump_increment > 1e20 {
            const FACTOR: f64 = 1e-20;
            self.clauses.rescale_activity(FACTOR as f32);
            self.analysis.clause_bump_increment *= FACTOR;
        }
    }

    /// Decay the VSIDS score increment, honoring the mode-gating study
    /// switches (`bump_mode_gate_enabled` / `..._null_enabled`): cadical
    /// grows `score_inc` only while scores are the active heuristic
    /// (`analyze.cpp::bump_variable_score_inc` under `use_scores ()`), so
    /// under the gate the increment stays flat through focused phases and
    /// stable-mode EVSIDS ordering is not seeded by focused-phase pollution.
    /// Default (gates unset): unconditional, historical behavior.
    pub(super) fn decay_vsids(&mut self) {
        let scores_active =
            !self.config.use_vmtf || !self.config.focused_vmtf || self.restarts.stable;
        let gated = self.config.knobs.bump_mode_gate || self.config.knobs.bump_mode_gate_null;
        if scores_active || !gated {
            self.vsids.decay();
        }
    }

    /// The fatal soundness error set by a prior `add_clause`/assumption that
    /// reintroduced a BVE-eliminated variable (`None` when none has). When
    /// `Some`, `solve*` returns `Unknown` rather than guess.
    #[must_use]
    pub fn error(&self) -> Option<&SolverError> {
        self.fatal_error.as_ref()
    }

    /// Shrink-study failure-reason counters (debug instrumentation).
    #[must_use]
    /// Local-search walk counters (see `WalkCounters`).
    pub fn walk_counters(&self) -> WalkCounters {
        self.stats.walk
    }

    /// Restore cadical focused-mode VMTF scores (undoing a CDCL(T)-level
    /// `focused_vmtf = false` posture) mid-setup, before any search starts.
    /// See the `focused_vmtf` field's docs.
    pub fn restore_focused_vmtf(&mut self) {
        self.config.focused_vmtf = true;
    }
}

#[cfg(test)]
mod tests;

knob_table! {
    /// The experiment overrides of the SAT configuration that a process
    /// sets through its environment (ADR 0028): read once by
    /// [`Self::from_env`] and applied by [`Self::apply`]; the typed list,
    /// one row per typed field's variable, and an unset variable leaves
    /// the configuration's own value.
    pub struct SatEnvOverrides {
        /// `NIXIE_CHRONO_REUSE`: `1` on, anything else off.
        pub chrono_reuse: Option<bool> = "NIXIE_CHRONO_REUSE", None, |v: Value<'_>| Some(v.map(|v| v == "1"));
        /// `NIXIE_CHRONO_REUSE_AFTER`: an integer.
        pub chrono_reuse_after: Option<u64> = "NIXIE_CHRONO_REUSE_AFTER", None, knobs::opt_parse;
        /// `NIXIE_CHRONO_ALWAYS`: `1` on, anything else off.
        pub chrono_always: Option<bool> = "NIXIE_CHRONO_ALWAYS", None, |v: Value<'_>| Some(v.map(|v| v == "1"));
        /// `NIXIE_SAT_CACHING`: an integer.
        pub sat_caching: Option<u8> = "NIXIE_SAT_CACHING", None, knobs::opt_parse;
        /// `NIXIE_WARMUP`: `0` off, anything else on.
        pub walk_warmup: Option<bool> = "NIXIE_WARMUP", None, |v: Value<'_>| Some(v.map(|v| v != "0"));
    }
}

impl SatEnvOverrides {
    /// Apply the overrides that are set to `config`.
    pub fn apply(&self, config: &mut SolverConfig) {
        if let Some(on) = self.chrono_reuse {
            config.chrono_reuse = on;
        }
        if let Some(after) = self.chrono_reuse_after {
            config.chrono_reuse_after = after;
            config.chrono_reuse = true;
        }
        if let Some(on) = self.chrono_always {
            config.chrono_always = on;
        }
        if let Some(n) = self.sat_caching {
            config.sat_caching = n;
        }
        if let Some(on) = self.walk_warmup {
            config.walk_warmup = on;
        }
    }
}

impl SolverConfig {
    /// This configuration with the process's experiment overrides applied
    /// ([`SatEnvOverrides::from_env`]): the form a front end builds for the
    /// user's run, so an A/B through the environment keeps working.
    #[must_use]
    pub fn with_env_overrides(mut self) -> Self {
        SatEnvOverrides::from_env().apply(&mut self);
        self.knobs = SatKnobs::from_env();
        self
    }
}
