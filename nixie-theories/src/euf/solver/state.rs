//! The components of [`super::EufSolver`] that have one owner (ADR 0029
//! rule 3): fields only one of the solver's files touches live in a struct of
//! their own, and the flat solver holds the struct.

use super::{DiseqPairTrailEntry, EqAtomWatch};
use crate::prelude::*;
use nixie_core::TermId;
use nixie_core::lru_cache::LruCache;

/// The per-class watch lists of the asserted disequalities, the refcounted
/// index of their endpoint pairs, and the two undo trails a pop replays.
#[derive(Debug, Default)]
pub(super) struct DiseqWatches {
    /// Per-representative watch list of disequality indices: `diseq_watch[rep]`
    /// holds every asserted disequality with an endpoint currently in `rep`'s
    /// class. On a merge the loser class's watched disequalities are tested
    /// (both endpoints now equal -> conflict) and copied to the winner, so a
    /// violation is caught at the merge that causes it and `check_conflicts`
    /// never scans all disequalities. Mirrors the `use_list` migration + trailing.
    pub(super) watch: Vec<Vec<u32>>,
    /// Undo trail for `diseq_watch` appends: the rep whose list was extended.
    pub(super) watch_trail: Vec<u32>,
    /// Scope checkpoints into `diseq_watch_trail`, parallel to `sig_trail_limits`.
    pub(super) watch_trail_limits: Vec<usize>,
    /// Refcounted map from `ordered_pair(find(lhs), find(rhs))` of every *live*
    /// asserted disequality to how many disequalities currently share that key.
    /// Maintained incrementally: `assert_diseq` counts its key in, and every
    /// merge rewrites the cached keys of the disequalities watched on the
    /// losing class (a key can only change when one of its endpoint classes
    /// merges, and the losing class's watch list holds exactly the
    /// disequalities with an endpoint there – the surviving root keeps its
    /// id, so a key on the winning side reads the same before and after).
    /// Lets [`super::EufSolver::are_proven_disequal`] answer with two root lookups + one
    /// hash probe instead of walking (and re-finding) the whole per-class
    /// watch list.
    pub(super) pair_counts: FxHashMap<(u32, u32), u32>,
    /// Undo trail for `diseq_pair_counts` mutations, replayed LIFO by `pop()`.
    pub(super) pair_trail: Vec<DiseqPairTrailEntry>,
    /// Scope checkpoints into `diseq_pair_trail`, parallel to `sig_trail_limits`.
    pub(super) pair_trail_limits: Vec<usize>,
}

/// The per-node watch lists of the equality atoms, the queue of atoms awaiting
/// a propagation, and the epoch that bounds re-enqueueing.
#[derive(Debug)]
pub(super) struct AtomWatches {
    /// Watch lists for equality atoms, indexed by node id: every registered
    /// [`super::EqAtomWatch`] whose endpoint `a` or `b` is currently in this node's
    /// class.  Migrated on merge exactly like `use_list`, so a merge only
    /// revisits the atoms whose classes changed – never the whole atom set.
    pub(super) watch: Vec<Vec<EqAtomWatch>>,
    /// Undo trail for `atom_watch` appends: the node whose list was extended.
    pub(super) watch_trail: Vec<u32>,
    /// Scope checkpoints into `atom_watch_trail`, parallel to `sig_trail_limits`.
    pub(super) watch_trail_limits: Vec<usize>,
    /// Atoms whose two endpoints just became equal or proven disequal, awaiting
    /// the theory manager to turn them into SAT propagations.  Bounded: the
    /// propagation is search guidance only (any dropped notification is later
    /// rediscovered by the decision machinery), so a bound costs completeness
    /// of *propagation*, never of the verdict.
    pub(super) forced_eq_queue: Vec<EqAtomWatch>,
    /// Monotonic epoch, bumped on every `pop()`.  An atom is enqueued at most
    /// once per epoch (see `atom_enqueued_epoch`): within one epoch – i.e.
    /// between two backtracks – a delivered notification cannot become more
    /// true, so re-triggering merges would only rebuild the same entry.  A pop
    /// changes the epoch, making every atom re-eligible exactly when the SAT
    /// core may have unassigned it.
    pub(super) epoch: u64,
    /// Epoch at which each variable's atom was last enqueued (indexed by
    /// `Var::index()`), suppressing duplicate queue churn.
    pub(super) enqueued_epoch: Vec<u64>,
}

impl AtomWatches {
    /// Empty watch lists at epoch 1 (the first pop moves to epoch 2, as the
    /// flat solver's constructor always started it).
    pub(super) fn new() -> Self {
        Self {
            watch: Vec::new(),
            watch_trail: Vec::new(),
            watch_trail_limits: Vec::new(),
            forced_eq_queue: Vec::new(),
            epoch: 1,
            enqueued_epoch: Vec::new(),
        }
    }
}

/// Reusable scratch of the parent-pointer proof-forest LCA explanation walk
/// (Nieuwenhuis & Oliveras, RTA 2005; issue #146) and the explanation cache.
#[derive(Debug)]
pub(super) struct ExplainState {
    /// Generation stamps for lockstep alternating LCA search, indexed by node id.
    pub(super) seen_gen: Vec<u32>,
    /// Monotonic generation counter (each search consumes two stamps: `gen_a`, `gen_b`).
    pub(super) generation: u32,
    /// Reusable stack holding the `from -> lca` nodes so edges can be emitted
    /// in exact `to -> from` order without heap allocation.
    pub(super) from_path: Vec<u32>,
    /// Reusable worklist of node pairs whose equality still has to be explained.
    ///
    /// `try_explain_equality` discharges the argument sub-goals of a congruence
    /// edge through this list instead of recursing, so its stack consumption is
    /// constant no matter how deeply the terms nest.
    pub(super) todo: Vec<(u32, u32)>,
    /// Pairs already scheduled on `todo` during the current explanation,
    /// normalized via `ordered_pair`. Expanding every pair at most once avoids
    /// redundant LCA walks and bounds the loop by distinct node pairs.
    pub(super) enqueued: FxHashSet<(u32, u32)>,
    /// Bounded LRU cache for explanation results, cleared on any merge/pop/reset.
    pub(super) cache: LruCache<(u32, u32), Vec<TermId>>,
}

impl ExplainState {
    pub(super) fn new(cache_capacity: usize) -> Self {
        Self {
            seen_gen: Vec::new(),
            generation: 0,
            from_path: Vec::new(),
            todo: Vec::new(),
            enqueued: FxHashSet::default(),
            cache: LruCache::new(cache_capacity),
        }
    }
}
