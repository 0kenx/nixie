//! Standalone checking of finite-graph reachability and acyclicity lemmas.
//!
//! No callback state, incremental view, or propagation code is consulted:
//! the checker recomputes explicit closures over the immutable statement
//! with plain BFS/Kahn algorithms (different code from the propagator's
//! maintained views, like the exhaustive oracles). The caller must retain
//! and authenticate the original statement, then separately check current
//! premise truth.

use crate::prelude::*;
use nixie_core::ast::TermId;

/// Immutable original graph declaration: its fixed vertex universe, every
/// edge's ordered pair and Boolean presence atom (with negation), every
/// reified reachability atom, and the acyclicity atom if declared. Obtain
/// it through `GraphModel::statements` before consuming the model; term IDs
/// belong to that model's term manager.
#[derive(Debug, Clone)]
pub struct GraphStatement {
    /// Shared identity: two statements over one `Arc` are the same
    /// declaration (the edge list is append-only before registration).
    edges: Arc<[(u32, u32, TermId, TermId)]>,
    /// `(from, to, atom, negation)` per reified reach atom.
    reach: Arc<[(u32, u32, TermId, TermId)]>,
    /// Acyclicity atom and its negation, if declared.
    acyclic: Option<(TermId, TermId)>,
    vertices: usize,
    false_term: TermId,
    /// `(from, to)` per edge, packed back to back for the witness checks'
    /// edge scans – the full 16-byte tuples interleave the atom/negation
    /// payload the scans never touch, doubling their cache footprint.
    /// Behind an `Arc` so statement clones stay O(1). A pure function of
    /// `edges` (see the manual `PartialEq`).
    endpoints: Arc<[(u32, u32)]>,
    /// Literal → reach row, so a certificate check asks "which pair does
    /// this conclusion name" in expected O(1) instead of scanning every
    /// reach declaration. Behind an `Arc` so statement clones stay O(1).
    /// A pure function of `reach` (see the manual `PartialEq`).
    reach_index: Arc<ReachIndex>,
}

/// The reified reach atoms of a [`GraphStatement`], by literal.
///
/// `GraphCertificate::check` runs once per consequence the propagator
/// emits inside the CDCL loop, and each check begins by resolving its
/// conclusion to the `(from, to)` pair it names. That resolution was a
/// scan of the reach declarations, so a statement with `R` of them paid
/// Θ(R) per certificate – Θ(R²) for the `R` one-edge certificates a dense
/// propagation round produces: 8,000 of them took 8.9 ms, against 0.16 ms
/// now (`agent/memory/studies/2026-11-27-five-walks-paid-once.md`) – and the
/// conflict form, which classified every premise as a graph literal or
/// not, scanned them per premise too.  Both maps are built once, with the
/// statement, and answer in expected O(1). A literal declared by two rows
/// resolves to the **first** row, as the scans' `find` did.
#[derive(Debug, Default)]
struct ReachIndex {
    /// Reach atom → its row.
    by_atom: FxHashMap<TermId, u32>,
    /// Reach negation → its row.
    by_negation: FxHashMap<TermId, u32>,
}

impl ReachIndex {
    /// Index `reach` by atom and by negation, first declaration winning.
    fn new(reach: &[(u32, u32, TermId, TermId)]) -> Self {
        let mut index = Self::default();
        for (row, &(_, _, atom, negation)) in reach.iter().enumerate() {
            index.by_atom.entry(atom).or_insert(row as u32);
            index.by_negation.entry(negation).or_insert(row as u32);
        }
        index
    }

    /// Is `term` one of the indexed reach literals?
    fn contains(&self, term: TermId) -> bool {
        self.by_atom.contains_key(&term) || self.by_negation.contains_key(&term)
    }
}

impl Eq for GraphStatement {}

impl PartialEq for GraphStatement {
    /// Declaration equality. The packed `endpoints` and the `reach_index`
    /// are pure functions of `edges` and `reach`, so they are not compared.
    fn eq(&self, other: &Self) -> bool {
        self.edges == other.edges
            && self.reach == other.reach
            && self.acyclic == other.acyclic
            && self.vertices == other.vertices
            && self.false_term == other.false_term
    }
}

/// Invalid graph lemma; malformed structure is an error, never a panic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GraphProofError(pub &'static str);
impl core::fmt::Display for GraphProofError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.0)
    }
}
impl core::error::Error for GraphProofError {}

/// Untrusted witness for `premises => conclusion` relative to one original
/// graph declaration. The witness names the statement and carries an
/// explicit justification structure the checker verifies directly –
/// **no search, no closure recomputation** (the certificate path runs per
/// emitted consequence inside the CDCL loop, so it must be linear in the
/// witness; the recompute-based [`GraphStatement::check_lemma`] remains
/// the cold-boundary checker for recorded proof lemmas, where no witness
/// is available).
#[derive(Debug, Clone)]
pub enum GraphRule {
    /// `reach(from, to)` witnessed by an explicit edge-index walk: the
    /// first edge leaves `from`, each edge's head is the next one's tail,
    /// the last head is `to`, and every walked edge's presence atom is a
    /// premise. A closed walk (last head == from == to) witnesses the
    /// self-pair cycle reading.
    Path {
        /// Walk source vertex.
        from: u32,
        /// Walk target vertex.
        to: u32,
        /// Edge indices, in walk order.
        edges: Vec<u32>,
    },
    /// `¬reach(from, to)` witnessed by a successor-closed vertex set
    /// `closed`: `from ∈ closed`, `to ∉ closed`, and every edge whose
    /// tail is in `closed` while its head is not has its negation among
    /// the premises – so no premise-true edge leaves the set, and
    /// nothing reachable from `from` escapes it. The set is carried as a
    /// **membership bitmap** (vertex `v` ∈ closed ⇔ bit `v` set), shared
    /// by every rule the emitting memo produces: the emitting closure
    /// computes it once per lifetime as the packed complement of its
    /// `seen` array, and the per-consequence check then runs pure bit
    /// tests – no set materialization on the checking path at all.
    Cut {
        /// Separated source vertex.
        from: u32,
        /// Separated target vertex.
        to: u32,
        /// The closed vertex set as a membership bitmap (`vertices` bits).
        closed: Arc<[u64]>,
    },
    /// `¬acyclic` witnessed by an explicit directed cycle of edge
    /// indices, every walked edge's presence atom a premise.
    Cycle {
        /// Edge indices, in cycle order.
        edges: Vec<u32>,
    },
    /// `acyclic` witnessed by a topological order of the vertices: a
    /// permutation where every non-refuted edge ascends. Checking is
    /// O(vertices + edges) with O(1) work per edge – no search, no
    /// closure. (The all-edges-refuted form is the degenerate order.)
    TopoOrder {
        /// A permutation of all vertex indices.
        order: Vec<u32>,
    },
    /// `¬reach(v, v)` (the self-pair cycle reading) witnessed by the
    /// ≥1-step forward closure `closed` of `v` over non-refuted edges:
    /// `v ∉ closed`, and every non-refuted edge whose tail is in
    /// `closed ∪ {v}` has its head in `closed`. By induction `closed`
    /// contains every vertex reachable from `v` in ≥1 steps, so `v ∉
    /// closed` means no cycle through `v`. (A separating set cannot
    /// witness the self-pair – `v` would have to be on both sides.)
    NoCycleThrough {
        /// The vertex the cycle must pass through.
        v: u32,
        /// The ≥1-step forward closure as a membership bitmap
        /// (`vertices` bits).
        closed: Arc<[u64]>,
    },
}

#[cfg(feature = "std")]
std::thread_local! {
    // stateless: diagnostic counters of the cut verifications – how many
    // ran, how many edges they scanned, how many crossing edges they
    // found, and how many distinct cut geometries (statement, bitmap)
    // they met – read by the measurement on reusing a cut's crossing
    // edges (study on issue #107).
    static CUT_CHECKS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    static CUT_EDGE_TESTS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    static CUT_CROSSINGS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    static CUT_GEOMETRIES: core::cell::RefCell<FxHashSet<(usize, u64)>> =
        core::cell::RefCell::new(FxHashSet::default());
    static CUT_REUSES: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

/// The cut verifications of [`GraphRule::Cut`] on this thread so far as
/// `(checks, edges scanned, crossing edges found, distinct geometries,
/// reuses of a geometry)` – a geometry being a (statement, closed set)
/// pair, the thing a crossing-edge cache would key on.  Diagnostic only.
#[cfg(feature = "std")]
#[must_use]
pub fn cut_reuse_counts() -> (u64, u64, u64, usize, u64) {
    (
        CUT_CHECKS.with(core::cell::Cell::get),
        CUT_EDGE_TESTS.with(core::cell::Cell::get),
        CUT_CROSSINGS.with(core::cell::Cell::get),
        CUT_GEOMETRIES.with(|g| g.borrow().len()),
        CUT_REUSES.with(core::cell::Cell::get),
    )
}

/// Reset [`cut_reuse_counts`] to zero.
#[cfg(feature = "std")]
pub fn reset_cut_reuse_counts() {
    CUT_CHECKS.with(|c| c.set(0));
    CUT_EDGE_TESTS.with(|c| c.set(0));
    CUT_CROSSINGS.with(|c| c.set(0));
    CUT_GEOMETRIES.with(|g| g.borrow_mut().clear());
    CUT_REUSES.with(|c| c.set(0));
}

/// A solver-owned memory of the cut verifications: per cut geometry, the
/// statement edges that cross the closed set (tail inside, head outside).
///
/// A `Cut` check scans every statement edge to find the crossings whose
/// refutation it must see – and the propagator re-emits the same cut
/// across the pops of a search: on the FSM synthesis family's worst
/// instance 6 154 checks scanned 110 M edges to meet 112 geometries, 98 %
/// of the checks repeating one (the measurement below the counters;
/// `studies/2026-12-05-issue-107-cut-reuse.md`).  The geometry is keyed by
/// the identity of the two `Arc`s it is a function of – the statement's
/// edge list and the closed-set bitmap – and the entry HOLDS clones of
/// both, so an address cannot be reused by a younger pair while cached:
/// a hit is the same edges and the same closed set, never a collision.
/// `NoCycleThrough` keys with its vertex too, since its region is `closed
/// ∪ {v}`.  Bounded: past `cap` entries the cache is cleared (a run with
/// more live geometries than the cap pays a scan per new geometry, as
/// before the cache).
/// The geometries a default cache holds before it clears.
const CUT_CACHE_CAP: usize = 4096;

/// The cut geometries a run has verified, with their crossing edges; see
/// the module documentation above the counters.  Owned by the solver that
/// verifies, never by the thread.
#[derive(Debug)]
pub struct CutCache {
    entries:
        FxHashMap<(usize, usize, u32), (Arc<[(u32, u32, TermId, TermId)]>, Arc<[u64]>, Vec<u32>)>,
    cap: usize,
}

impl Default for CutCache {
    fn default() -> Self {
        Self::with_cap(CUT_CACHE_CAP)
    }
}

impl CutCache {
    /// A cache holding at most `cap` geometries.
    #[must_use]
    pub fn with_cap(cap: usize) -> Self {
        Self {
            entries: FxHashMap::default(),
            cap: cap.max(1),
        }
    }

    /// The geometries held.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether no geometry is held.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Forget every geometry.
    pub fn clear(&mut self) {
        self.entries.clear();
    }

    /// A geometry's key: the two `Arc`s' data addresses (thin pointers –
    /// the slices' fat pointers cannot be cast) and the region's vertex.
    fn key(
        edges: &Arc<[(u32, u32, TermId, TermId)]>,
        bits: &Arc<[u64]>,
        region_vertex: u32,
    ) -> (usize, usize, u32) {
        (
            Arc::as_ptr(edges) as *const u8 as usize,
            Arc::as_ptr(bits) as *const u8 as usize,
            region_vertex,
        )
    }

    /// The crossing edges of `(edges, bits, region_vertex)`, if held.
    fn get(
        &self,
        edges: &Arc<[(u32, u32, TermId, TermId)]>,
        bits: &Arc<[u64]>,
        region_vertex: u32,
    ) -> Option<&[u32]> {
        self.entries
            .get(&Self::key(edges, bits, region_vertex))
            .map(|(_, _, ids)| ids.as_slice())
    }

    /// Hold the crossing edges of `(edges, bits, region_vertex)`; the two
    /// `Arc`s are cloned into the entry so their addresses stay taken.
    fn insert(
        &mut self,
        edges: &Arc<[(u32, u32, TermId, TermId)]>,
        bits: &Arc<[u64]>,
        region_vertex: u32,
        ids: Vec<u32>,
    ) {
        if self.entries.len() >= self.cap {
            self.entries.clear();
        }
        self.entries.insert(
            Self::key(edges, bits, region_vertex),
            (edges.clone(), bits.clone(), ids),
        );
    }
}

/// A consequence's graph witness: the statement it refers to plus the
/// rule structure.  Constructed by the propagator at emission (from data
/// its search already produced) and verified in linear time.
#[derive(Debug, Clone)]
pub struct GraphCertificate {
    statement: GraphStatement,
    rule: GraphRule,
}

impl GraphCertificate {
    /// Construct an untrusted witness; call `check` before accepting it.
    #[must_use]
    pub fn new(statement: GraphStatement, rule: GraphRule) -> Self {
        Self { statement, rule }
    }

    /// Referenced statement, which a consumer must authenticate independently.
    #[must_use]
    pub fn statement(&self) -> &GraphStatement {
        &self.statement
    }

    /// The witness structure (for introspection and tests).
    #[must_use]
    pub fn rule(&self) -> &GraphRule {
        &self.rule
    }

    /// Exact identity of a registered graph, preserved across clones.
    #[must_use]
    pub fn is_for(&self, original: &GraphStatement) -> bool {
        self.statement.is_same(original)
    }

    /// Check the exact implication against an independently retained
    /// original. Unused or foreign premises are harmless weakening; their
    /// current truth is the adapter's separate concern.
    pub fn check(
        &self,
        original: &GraphStatement,
        conclusion: TermId,
        premises: &[TermId],
    ) -> Result<(), GraphProofError> {
        self.check_cached(original, conclusion, premises, None)
    }

    /// [`Self::check`] with a [`CutCache`]: the cut rules' crossing edges
    /// are read from the cache when the geometry is held and computed by
    /// the scan otherwise; every other rule is checked as before.
    pub fn check_cached(
        &self,
        original: &GraphStatement,
        conclusion: TermId,
        premises: &[TermId],
        cache: Option<&mut CutCache>,
    ) -> Result<(), GraphProofError> {
        if !self.statement.is_same(original) {
            return Err(GraphProofError("certificate references a different graph"));
        }
        // A conflict (`false` concluded) recurses through its graph
        // literal: the premises include the offending literal, whose
        // opposite the rest must imply. Edge literals never collide with
        // graph literals, so the premise sets below are unaffected by the
        // substitution.
        let (conclusion, premises) = if conclusion == self.statement.false_term {
            let mut literal = None;
            let rest: Vec<TermId> = premises
                .iter()
                .copied()
                .filter(|&p| {
                    if self.statement.is_graph_literal(p) && literal.is_none() {
                        literal = Some(p);
                        false
                    } else {
                        true
                    }
                })
                .collect();
            let opposite = literal
                .and_then(|l| self.statement.negation_of(l))
                .ok_or(GraphProofError("conflict premise cites no graph literal"))?;
            (opposite, rest)
        } else {
            (conclusion, premises.to_vec())
        };
        // One premise-membership set; edges are classified individually
        // (a term may be one edge's atom AND another's negation when a
        // model uses `g` and `¬g` as guards, so a global atom/negation
        // partition would misfile it).
        let premise_set: FxHashSet<TermId> = premises.iter().copied().collect();
        let edges = self.statement.edges();
        let in_range = |i: u32| -> Result<usize, GraphProofError> {
            usize::try_from(i)
                .ok()
                .filter(|&i| i < edges.len())
                .ok_or(GraphProofError("witness cites an unknown edge"))
        };
        match &self.rule {
            GraphRule::Path {
                from,
                to,
                edges: walked,
            } => {
                let (want_from, want_to, _) = self.statement.reach_pair_of(conclusion)?;
                if *from != want_from || *to != want_to || walked.is_empty() {
                    return Err(GraphProofError("path witness endpoints mismatch"));
                }
                let mut at = *from;
                for &i in walked {
                    let e = edges[in_range(i)?];
                    if e.0 != at {
                        return Err(GraphProofError("path witness walk is broken"));
                    }
                    if !premise_set.contains(&e.2) {
                        return Err(GraphProofError(
                            "path witness edge is not a positive premise",
                        ));
                    }
                    at = e.1;
                }
                if at != *to {
                    return Err(GraphProofError("path witness does not arrive"));
                }
                Ok(())
            }
            GraphRule::Cut { from, to, closed } => {
                let (want_from, want_to, _) = self.statement.reach_pair_of_negation(conclusion)?;
                if *from != want_from || *to != want_to {
                    return Err(GraphProofError("cut witness endpoints mismatch"));
                }
                // The witness bitmap is used as-is (pure bit tests; no set
                // materialization on the checking path – this check runs
                // per emitted consequence, and over product-scale statements
                // both hash sets and per-check fills dominated certificate
                // checking). Endpoints come from the statement's packed
                // (from, to) array – half the cache footprint of the full
                // edge tuples – and only actual crossing edges touch the
                // atom/negation payload.
                let bits = closed;
                if bits.len() != self.statement.vertices_count().div_ceil(64) {
                    return Err(GraphProofError("cut witness bitmap is mis-sized"));
                }
                if !bit_get(bits, *from) || bit_get(bits, *to) {
                    return Err(GraphProofError(
                        "cut witness set does not separate the pair",
                    ));
                }
                #[cfg(feature = "std")]
                {
                    CUT_CHECKS.with(|c| c.set(c.get() + 1));
                    CUT_EDGE_TESTS.with(|c| c.set(c.get() + self.statement.edges.len() as u64));
                    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
                    for &word in bits.iter() {
                        hash ^= word;
                        hash = hash.wrapping_mul(0x100_0000_01b3);
                    }
                    // The statement's identity is its edge list's address.
                    let key = (self.statement.edges.as_ptr() as usize, hash);
                    if !CUT_GEOMETRIES.with(|g| g.borrow_mut().insert(key)) {
                        CUT_REUSES.with(|c| c.set(c.get() + 1));
                    }
                }
                // The crossing edges – tail in the set, head outside – whose
                // refutation the check must see: from the cache when the
                // geometry is held, from one scan of the endpoints otherwise.
                let cached = cache.as_ref().and_then(|cache| {
                    cache
                        .get(&self.statement.edges, bits, u32::MAX)
                        .map(<[u32]>::to_vec)
                });
                let from_cache = cached.is_some();
                let crossings: Vec<u32> = match cached {
                    Some(ids) => ids,
                    None => {
                        let mut ids = Vec::new();
                        for (i, &(from_e, to_e)) in self.statement.endpoints().iter().enumerate() {
                            if bit_get(bits, from_e) && !bit_get(bits, to_e) {
                                ids.push(i as u32);
                            }
                        }
                        ids
                    }
                };
                #[cfg(feature = "std")]
                CUT_CROSSINGS.with(|c| c.set(c.get() + crossings.len() as u64));
                // Every crossing edge must be premise-refuted.
                for &i in &crossings {
                    if !premise_set.contains(&self.statement.edges[i as usize].3) {
                        return Err(GraphProofError(
                            "cut witness set is crossed by an unrefuted edge",
                        ));
                    }
                }
                if !from_cache && let Some(cache) = cache {
                    cache.insert(&self.statement.edges, bits, u32::MAX, crossings);
                }
                Ok(())
            }
            GraphRule::Cycle { edges: walked } => {
                let (atom, negation) = self.statement.acyclic_pair_of(conclusion)?;
                let _ = atom;
                if conclusion != negation || walked.is_empty() {
                    return Err(GraphProofError(
                        "cycle witness must conclude the acyclicity negation",
                    ));
                }
                let start = edges[in_range(walked[0])?].0;
                let mut at = start;
                for &i in walked {
                    let e = edges[in_range(i)?];
                    if e.0 != at || !premise_set.contains(&e.2) {
                        return Err(GraphProofError("cycle witness is broken"));
                    }
                    at = e.1;
                }
                if at != start {
                    return Err(GraphProofError("cycle witness does not close"));
                }
                Ok(())
            }
            GraphRule::NoCycleThrough { v, closed } => {
                let (want_v, want_v2, _) = self.statement.reach_pair_of_negation(conclusion)?;
                if *v != want_v || want_v != want_v2 {
                    return Err(GraphProofError(
                        "no-cycle witness must conclude a self-pair negation",
                    ));
                }
                let bits = closed;
                if bits.len() != self.statement.vertices_count().div_ceil(64) {
                    return Err(GraphProofError("no-cycle witness bitmap is mis-sized"));
                }
                if bit_get(bits, *v) {
                    return Err(GraphProofError("no-cycle witness set contains the vertex"));
                }
                // The region whose leaving edges must be premise-refuted is
                // `closed ∪ {v}` (the `v` bit is tested inline – no copy of
                // the shared witness): from the cache when held, from one
                // scan otherwise.
                let cached = cache.as_ref().and_then(|cache| {
                    cache
                        .get(&self.statement.edges, bits, *v)
                        .map(<[u32]>::to_vec)
                });
                let from_cache = cached.is_some();
                let leaving: Vec<u32> = match cached {
                    Some(ids) => ids,
                    None => {
                        let mut ids = Vec::new();
                        for (i, &(from_e, to_e)) in self.statement.endpoints().iter().enumerate() {
                            if (bit_get(bits, from_e) || from_e == *v) && !bit_get(bits, to_e) {
                                ids.push(i as u32);
                            }
                        }
                        ids
                    }
                };
                for &i in &leaving {
                    if !premise_set.contains(&self.statement.edges[i as usize].3) {
                        return Err(GraphProofError(
                            "no-cycle witness is left by an unrefuted edge",
                        ));
                    }
                }
                if !from_cache && let Some(cache) = cache {
                    cache.insert(&self.statement.edges, bits, *v, leaving);
                }
                Ok(())
            }
            GraphRule::TopoOrder { order } => {
                let (atom, _) = self.statement.acyclic_pair_of(conclusion)?;
                if conclusion != atom {
                    return Err(GraphProofError(
                        "topological witness must conclude acyclicity",
                    ));
                }
                let vertices = self.statement.vertices_count();
                if order.len() != vertices || {
                    let mut seen = vec![false; vertices];
                    let mut ok = true;
                    for &v in order {
                        if v as usize >= vertices || seen[v as usize] {
                            ok = false;
                            break;
                        }
                        seen[v as usize] = true;
                    }
                    !ok
                } {
                    return Err(GraphProofError(
                        "topological witness is not a vertex permutation",
                    ));
                }
                let mut rank = vec![0u32; vertices];
                for (r, &v) in order.iter().enumerate() {
                    rank[v as usize] = r as u32;
                }
                for &(from_e, to_e, _, negation) in edges {
                    if !premise_set.contains(&negation)
                        && rank[from_e as usize] >= rank[to_e as usize]
                    {
                        return Err(GraphProofError(
                            "a non-refuted edge descends the topological order",
                        ));
                    }
                }
                Ok(())
            }
        }
    }
}

/// Membership test against a packed witness bitmap.
fn bit_get(bits: &[u64], v: u32) -> bool {
    let idx = v as usize;
    bits.get(idx / 64)
        .is_some_and(|word| word >> (idx % 64) & 1 == 1)
}

/// How a premise participates in a graph lemma.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PremiseKind {
    /// Edge presence atom: the edge is claimed true.
    EdgePresent(usize),
    /// Edge negation: the edge is claimed false.
    EdgeRefuted(usize),
    /// A reachability or acyclicity literal (conflict premises only).
    GraphLiteral,
    /// A term foreign to this statement: ignored (weakening).
    Foreign,
}

impl GraphStatement {
    /// Build a statement over an explicit declaration. The `edges` Arc is
    /// the identity anchor.
    #[must_use]
    pub fn new(
        vertices: usize,
        edges: Arc<[(u32, u32, TermId, TermId)]>,
        reach: Arc<[(u32, u32, TermId, TermId)]>,
        acyclic: Option<(TermId, TermId)>,
        false_term: TermId,
    ) -> Self {
        Self {
            endpoints: Arc::from(
                edges
                    .iter()
                    .map(|&(from, to, _, _)| (from, to))
                    .collect::<Vec<_>>()
                    .as_slice(),
            ),
            reach_index: Arc::new(ReachIndex::new(&reach)),
            edges,
            reach,
            acyclic,
            vertices,
            false_term,
        }
    }

    /// Same declaration (identity through the append-only edge list).
    #[must_use]
    pub fn is_same(&self, other: &GraphStatement) -> bool {
        Arc::ptr_eq(&self.edges, &other.edges)
    }

    /// The declaration's fixed vertex count.
    #[must_use]
    pub fn vertices_count(&self) -> usize {
        self.vertices
    }

    /// The declaration's edges as `(from, to, atom, negation)`.
    #[must_use]
    pub fn edges(&self) -> &[(u32, u32, TermId, TermId)] {
        &self.edges
    }

    /// The declaration's edge endpoints as packed `(from, to)` pairs, in
    /// edge order (the witness checks' scan view).
    #[must_use]
    pub fn endpoints(&self) -> &[(u32, u32)] {
        &self.endpoints
    }

    /// The declaration's reified reach atoms as `(from, to, atom, negation)`.
    #[must_use]
    pub fn reach_atoms(&self) -> &[(u32, u32, TermId, TermId)] {
        &self.reach
    }

    /// The `(from, to)` pair of the reach atom `conclusion`, if it is one
    /// (expected O(1): the conclusion is looked up in the literal index).
    fn reach_pair_of(&self, conclusion: TermId) -> Result<(u32, u32, TermId), GraphProofError> {
        self.reach_index
            .by_atom
            .get(&conclusion)
            .map(|&row| {
                let (f, t, atom, _) = self.reach[row as usize];
                (f, t, atom)
            })
            .ok_or(GraphProofError("conclusion is not a reach atom"))
    }

    /// The `(from, to)` pair whose **negation** is `conclusion`
    /// (expected O(1): the conclusion is looked up in the literal index).
    fn reach_pair_of_negation(
        &self,
        conclusion: TermId,
    ) -> Result<(u32, u32, TermId), GraphProofError> {
        self.reach_index
            .by_negation
            .get(&conclusion)
            .map(|&row| {
                let (f, t, _, negation) = self.reach[row as usize];
                (f, t, negation)
            })
            .ok_or(GraphProofError("conclusion is not a reach negation"))
    }

    /// The acyclicity `(atom, negation)` pair, if declared.
    fn acyclic_pair_of(&self, conclusion: TermId) -> Result<(TermId, TermId), GraphProofError> {
        self.acyclic
            .ok_or(GraphProofError("no acyclicity atom declared"))
            .and_then(|pair| {
                if pair.0 == conclusion || pair.1 == conclusion {
                    Ok(pair)
                } else {
                    Err(GraphProofError("conclusion is not the acyclicity literal"))
                }
            })
    }

    /// The declaration's acyclicity atom, if any.
    #[must_use]
    pub fn acyclic_atom(&self) -> Option<TermId> {
        self.acyclic.map(|(atom, _)| atom)
    }

    fn classify(&self, term: TermId) -> PremiseKind {
        for (i, &(_, _, atom, negation)) in self.edges.iter().enumerate() {
            if atom == term {
                return PremiseKind::EdgePresent(i);
            }
            if negation == term {
                return PremiseKind::EdgeRefuted(i);
            }
        }
        if self.reach_index.contains(term) {
            return PremiseKind::GraphLiteral;
        }
        if let Some((atom, negation)) = self.acyclic
            && (atom == term || negation == term)
        {
            return PremiseKind::GraphLiteral;
        }
        PremiseKind::Foreign
    }

    /// Vertices reachable from `source` through **at least one** edge
    /// selected by `keep` (explicit BFS; no incremental state), as a
    /// membership bitmap. The length-≥1 closure matches the reach atoms'
    /// semantics exactly: for `target == source` membership means a
    /// directed cycle through the source (a self-loop included).
    fn closure_ge1(&self, source: u32, keep: &dyn Fn(usize) -> bool) -> Vec<u64> {
        OutCsr::build(&self.edges, self.vertices, keep).closure_ge1(source)
    }

    /// Is the subgraph of `kept` edges acyclic? (Kahn's algorithm –
    /// iterative, explicit, independent of the propagator's detectors.)
    fn kept_is_acyclic(&self, keep: &dyn Fn(usize) -> bool) -> bool {
        let n = self.vertices;
        let mut indegree = vec![0usize; n];
        let mut outgoing: Vec<Vec<u32>> = vec![Vec::new(); n];
        for (i, &(from, to, _, _)) in self.edges.iter().enumerate() {
            if keep(i) {
                outgoing[from as usize].push(to);
                indegree[to as usize] += 1;
            }
        }
        let mut queue: Vec<usize> = (0..n).filter(|&v| indegree[v] == 0).collect();
        let mut removed = 0usize;
        let mut head = 0;
        while let Some(&v) = queue.get(head) {
            head += 1;
            removed += 1;
            for &w in &outgoing[v] {
                indegree[w as usize] -= 1;
                if indegree[w as usize] == 0 {
                    queue.push(w as usize);
                }
            }
        }
        removed == n
    }

    /// Does the subgraph of `kept` edges contain a directed cycle?
    /// (Iterative three-color DFS.)
    fn kept_has_cycle(&self, keep: &dyn Fn(usize) -> bool) -> bool {
        // colors: 0 white, 1 gray, 2 black
        let n = self.vertices;
        let mut color = vec![0u8; n];
        let mut outgoing: Vec<Vec<(u32, usize)>> = vec![Vec::new(); n];
        for (i, &(from, to, _, _)) in self.edges.iter().enumerate() {
            if keep(i) {
                outgoing[from as usize].push((to, i));
            }
        }
        for start in 0..n {
            if color[start] != 0 {
                continue;
            }
            // Stack of (vertex, next out-position).
            let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
            color[start] = 1;
            while let Some(&mut (v, ref mut next)) = stack.last_mut() {
                if *next >= outgoing[v].len() {
                    color[v] = 2;
                    stack.pop();
                    continue;
                }
                let (to, _) = outgoing[v][*next];
                *next += 1;
                match color[to as usize] {
                    0 => {
                        color[to as usize] = 1;
                        stack.push((to as usize, 0));
                    }
                    1 => return true,
                    _ => {}
                }
            }
        }
        false
    }

    /// Check `premises => conclusion` against this immutable declaration.
    ///
    /// - `reach(u,v)` concluded: valid iff `v` lies in the length-≥1
    ///   closure of `u` over edges whose **presence atom** is a premise.
    /// - `¬reach(u,v)` concluded: valid iff `v` lies outside the closure
    ///   over edges **not refuted** by a premise negation.
    /// - `acyclic` concluded: valid iff the non-refuted edges are acyclic.
    /// - `¬acyclic` concluded: valid iff the present edges contain a cycle.
    /// - `false` concluded (conflict): the premises must include one graph
    ///   literal whose opposite the remaining premises imply (recursion).
    ///
    /// Foreign premises are ignored (weakening). Every check recomputes an
    /// explicit closure over the declaration – the propagator is untrusted.
    pub fn check_lemma(
        &self,
        conclusion: TermId,
        premises: &[TermId],
    ) -> Result<(), GraphProofError> {
        if conclusion == self.false_term {
            // Conflict: locate the single graph literal among the premises
            // and check the opposite implication of the rest.
            let mut literal = None;
            let mut rest = Vec::with_capacity(premises.len());
            for &p in premises {
                if self.classify(p) == PremiseKind::GraphLiteral {
                    if literal.is_some() {
                        // More than one graph literal: the pairwise
                        // contradiction case is covered by checking any
                        // single one against the rest (the adapter's truth
                        // gate guarantees both are currently true).
                        rest.push(p);
                    } else {
                        literal = Some(p);
                    }
                } else {
                    rest.push(p);
                }
            }
            let Some(literal) = literal else {
                return Err(GraphProofError(
                    "graph conflict premise cites no graph literal",
                ));
            };
            let opposite = self
                .negation_of(literal)
                .ok_or(GraphProofError("conflict literal has no graph negation"))?;
            return self.check_lemma(opposite, &rest);
        }
        // Reach conclusions.
        for &(from, to, atom, negation) in self.reach.iter() {
            let polarity = if conclusion == atom {
                true
            } else if conclusion == negation {
                false
            } else {
                continue;
            };
            let valid = if polarity {
                // Present edges: presence atom among the premises.
                let closure = self.closure_ge1(from, &|i| {
                    let atom = self.edges[i].2;
                    premises.contains(&atom)
                });
                bit_get(&closure, to)
            } else {
                // Non-refuted edges: negation not among the premises.
                let closure = self.closure_ge1(from, &|i| {
                    let negation = self.edges[i].3;
                    !premises.contains(&negation)
                });
                !bit_get(&closure, to)
            };
            return if valid {
                Ok(())
            } else {
                Err(GraphProofError("reachability lemma is not justified"))
            };
        }
        // Acyclicity conclusions.
        if let Some((atom, negation)) = self.acyclic {
            let polarity = if conclusion == atom {
                true
            } else if conclusion == negation {
                false
            } else {
                return Err(GraphProofError(
                    "conclusion is not a graph literal of this statement",
                ));
            };
            let valid = if polarity {
                self.kept_is_acyclic(&|i| !premises.contains(&self.edges[i].3))
            } else {
                self.kept_has_cycle(&|i| premises.contains(&self.edges[i].2))
            };
            return if valid {
                Ok(())
            } else {
                Err(GraphProofError("acyclicity lemma is not justified"))
            };
        }
        Err(GraphProofError(
            "conclusion is not a graph literal of this statement",
        ))
    }

    /// Is `term` a reach or acyclicity literal of this statement?
    /// (Expected O(1): the reach literals are read from the literal index.)
    #[must_use]
    fn is_graph_literal(&self, term: TermId) -> bool {
        self.reach_index.contains(term)
            || self
                .acyclic
                .is_some_and(|(atom, negation)| atom == term || negation == term)
    }

    /// The statement's negation term for a graph literal, if it is one
    /// (expected O(1): the reach literals are read from the literal index).
    #[must_use]
    fn negation_of(&self, term: TermId) -> Option<TermId> {
        if let Some(&row) = self.reach_index.by_atom.get(&term) {
            return Some(self.reach[row as usize].3);
        }
        if let Some(&row) = self.reach_index.by_negation.get(&term) {
            return Some(self.reach[row as usize].2);
        }
        if let Some((atom, negation)) = self.acyclic {
            if atom == term {
                return Some(negation);
            }
            if negation == term {
                return Some(atom);
            }
        }
        None
    }

    /// Independently validate a complete assignment against the
    /// declaration: every reach atom equals the closure truth over the
    /// `true`-valued edges, and the acyclicity atom equals the cycle test.
    /// `value` answers each edge atom's model value; `None` (unknown)
    /// fails closed. This is the model-level analogue of `check_lemma`,
    /// used by both the ordinary replay gate and certified checks.
    ///
    /// The present-edge subgraph is built as adjacency once, and each
    /// distinct source's closure is computed once and shared by every reach
    /// atom that names it. The closures were recomputed per atom, each by
    /// scanning the whole edge list for every vertex it reached: an n-edge
    /// chain with n atoms from one source cost Θ(n³) here (512 edges and 512
    /// atoms: 23.1 ms per check, against 4 µs with one traversal per
    /// source; `agent/memory/studies/2026-11-27-five-walks-paid-once.md`), where
    /// this form is linear in the graph plus the atoms. The verdicts are
    /// unchanged, and reach atoms are still examined in declaration order,
    /// so the first atom to fail is the same one.
    pub fn check_model(
        &self,
        value: &dyn Fn(TermId) -> Option<bool>,
    ) -> Result<(), GraphProofError> {
        let edge_values: Vec<bool> = self
            .edges
            .iter()
            .map(|&(_, _, atom, _)| value(atom))
            .collect::<Option<_>>()
            .ok_or(GraphProofError("edge atom has no model value"))?;
        let present = OutCsr::build(&self.edges, self.vertices, &|i| edge_values[i]);
        let mut closures: Vec<Option<Vec<u64>>> = vec![None; self.vertices];
        let mut reached = |source: u32, target: u32| -> bool {
            let Some(closure) = closures.get_mut(source as usize) else {
                // A source outside the vertex universe leaves nowhere.
                return false;
            };
            bit_get(
                closure.get_or_insert_with(|| present.closure_ge1(source)),
                target,
            )
        };
        for &(from, to, atom, _) in self.reach.iter() {
            let Some(expected) = value(atom) else {
                return Err(GraphProofError("reach atom has no model value"));
            };
            if reached(from, to) != expected {
                return Err(GraphProofError(
                    "reach atom disagrees with the closure oracle",
                ));
            }
        }
        if let Some((atom, _)) = self.acyclic {
            let Some(expected) = value(atom) else {
                return Err(GraphProofError("acyclic atom has no model value"));
            };
            if self.kept_is_acyclic(&|i| edge_values[i]) != expected {
                return Err(GraphProofError(
                    "acyclic atom disagrees with the cycle oracle",
                ));
            }
        }
        Ok(())
    }
}

/// The out-adjacency of a kept subgraph in CSR form: `offsets[v]..offsets[v + 1]`
/// indexes `heads` for the heads of `v`'s kept out-edges, in edge declaration
/// order. Built in one pass over the edges plus a prefix sum, so a closure
/// visits each kept edge at most once instead of scanning the whole edge list
/// for every vertex it reaches. Edges with an endpoint outside the universe
/// are left out: the closure's first step already ignored an out-of-range
/// head, and a tail outside the universe is reached by nothing.
struct OutCsr {
    offsets: Vec<usize>,
    heads: Vec<u32>,
}

impl OutCsr {
    fn build(
        edges: &[(u32, u32, TermId, TermId)],
        vertices: usize,
        keep: &dyn Fn(usize) -> bool,
    ) -> Self {
        let mut offsets = vec![0usize; vertices.saturating_add(1)];
        let mut kept: Vec<(u32, u32)> = Vec::new();
        for (i, &(from, to, _, _)) in edges.iter().enumerate() {
            if keep(i) && (from as usize) < vertices && (to as usize) < vertices {
                offsets[from as usize + 1] += 1;
                kept.push((from, to));
            }
        }
        for v in 0..vertices {
            offsets[v + 1] += offsets[v];
        }
        let mut heads = vec![0u32; kept.len()];
        let mut cursor = offsets.clone();
        for &(from, to) in &kept {
            let slot = &mut cursor[from as usize];
            heads[*slot] = to;
            *slot += 1;
        }
        Self { offsets, heads }
    }

    /// Vertices reachable from `source` through at least one kept edge, as a
    /// `vertices`-bit membership bitmap (`vertices` rounded up to a word).
    /// The source itself is a member only through a cycle back to it.
    fn closure_ge1(&self, source: u32) -> Vec<u64> {
        let words = self.offsets.len().saturating_sub(1).div_ceil(64);
        let mut seen = vec![0u64; words];
        let mut queue = Vec::new();
        let Some(row) = self.row(source) else {
            return seen;
        };
        for &to in row {
            let (word, bit) = (to as usize / 64, to as usize % 64);
            if seen[word] >> bit & 1 == 0 {
                seen[word] |= 1 << bit;
                queue.push(to);
            }
        }
        let mut head = 0;
        while let Some(&v) = queue.get(head) {
            head += 1;
            for &to in self.row(v).unwrap_or_default() {
                let (word, bit) = (to as usize / 64, to as usize % 64);
                if seen[word] >> bit & 1 == 0 {
                    seen[word] |= 1 << bit;
                    queue.push(to);
                }
            }
        }
        seen
    }

    /// The heads of `v`'s kept out-edges, or `None` when `v` is outside the
    /// universe.
    fn row(&self, v: u32) -> Option<&[u32]> {
        let v = v as usize;
        (v < self.offsets.len() - 1).then(|| &self.heads[self.offsets[v]..self.offsets[v + 1]])
    }
}

#[cfg(test)]
mod tests;
