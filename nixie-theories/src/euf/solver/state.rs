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

/// The reusable scratch of the explanation searches and the explanation
/// cache.
#[derive(Debug)]
pub(super) struct ExplainState {
    /// Reusable settled markers for `try_explain_equality`'s bottleneck search,
    /// stamped with ``generation`` instead of cleared between searches.
    pub(super) visited: Vec<u32>,
    /// Generation stamps marking which ``dist`/`parent` entries
    /// belong to the search currently running.
    pub(super) seen_gen: Vec<u32>,
    /// Monotonic generation counter for the stamped explain buffers.
    pub(super) generation: u32,
    /// Reusable distance table for `try_explain_equality`. Each entry packs the
    /// lexicographic cost `(max_edge_stamp << 32) | hop_count` of the best known
    /// path from the source, so ties on the bottleneck break by shortest path –
    /// an earliest *and* compact explanation.
    pub(super) dist: Vec<u64>,
    /// Reusable priority queue for `try_explain_equality`'s search, ordered by
    /// `(packed_cost, node)` ascending.
    pub(super) heap: crate::prelude::BinaryHeap<core::cmp::Reverse<(u64, u32)>>,
    /// Reusable parent-pointer table for explain_equality – parallel to `visited`.
    pub(super) parent: Vec<Option<(u32, usize)>>,
    /// Reusable worklist of node pairs whose equality still has to be explained.
    ///
    /// `explain_equality` discharges the argument sub-goals of a congruence edge
    /// through this list instead of recursing, so its stack consumption is
    /// constant no matter how deeply the terms nest.
    pub(super) todo: Vec<(u32, u32)>,
    /// Pairs already scheduled on `explain_todo` during the current explanation,
    /// normalized via `ordered_pair`. Expanding every pair at most once avoids
    /// redundant path searches and bounds the worklist loop by the number of
    /// distinct node pairs.
    pub(super) enqueued: FxHashSet<(u32, u32)>,
    /// Bounded LRU cache for explanation results.
    ///
    /// Maps `(a, b)` node-index pairs to the `Vec<TermId>` reason set returned by
    /// ``try_explain_equality``.  Only *complete* explanations are stored.  The
    /// cache is valid as long as the proof forest is unchanged; it is cleared
    /// eagerly whenever an edge is added (`propagate`), removed (`pop`), or the
    /// whole solver is `reset`, so a stale entry can never be observed.
    pub(super) cache: nixie_core::lru_cache::LruCache<(u32, u32), Vec<TermId>>,
}

impl ExplainState {
    /// Empty scratch and a cache of `cache_capacity` entries.
    pub(super) fn new(cache_capacity: usize) -> Self {
        Self {
            visited: Vec::new(),
            seen_gen: Vec::new(),
            generation: 0,
            dist: Vec::new(),
            heap: crate::prelude::BinaryHeap::new(),
            parent: Vec::new(),
            todo: Vec::new(),
            enqueued: FxHashSet::default(),
            cache: LruCache::new(cache_capacity),
        }
    }
}
