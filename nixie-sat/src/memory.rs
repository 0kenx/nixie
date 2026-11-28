//! Clause arena: contiguous header+literals storage for the clause database.
//!
//! This is the backing store `ClauseDatabase` (`clause.rs`) is built on. Each
//! clause occupies one slot – a 12-byte header immediately followed by its
//! `Lit` array – packed back-to-back in a single `Vec<u64>` buffer. A clause
//! reference ([`ClauseRef`]) is the byte offset of its slot.
//!
//! # Layout & alignment
//!
//! The buffer is a `Vec<u64>`, so the allocation is 8-byte aligned by
//! construction. Slot sizes are rounded up to a multiple of 8 bytes, so every
//! header sits at an 8-aligned offset (headers are `#[repr(C, align(4))]`,
//! 12 bytes). Literal arrays start at `header + 12`, which is 4-aligned –
//! exactly what `Lit` (`#[repr(transparent)]` over `u32`) requires. The
//! previous version of this arena stored headers in a `Vec<u8>` (align-1
//! guaranteed only) while reading them through aligned references –
//! unconstructible soundness that happened to work; it is fixed by the
//! `u64`-element buffer.
//!
//! # Lifetime invariants (the load-bearing ones)
//!
//! * **Slots are never reused, and relocation rewrites every holder.**
//!   Between compactions the arena is append-only: allocation only ever
//!   extends `pos`, so a `ClauseRef` names exactly one clause. This mirrors
//!   the no-slot-reuse soundness rule of `ClauseDatabase::add`: stale
//!   watch-list entries and trail reasons can hold a `ClauseRef` across
//!   deletions, and they must never come to name a *different* clause.
//!   [`ClauseArena::compact`] is the single exception to append-only: it
//!   relocates every live clause downward **in place** and **synchronously
//!   rewrites every outstanding ref holder** (watchers are rewritten from
//!   a validated relocation plan while their old headers are readable,
//!   then the database's `refs` table and arena move together)
//!   – an audit confirmed watchers are the only `ClauseRef` holders outside
//!   the database (`ClauseRef`'s inner offset is private to this module, so
//!   the audit is enforced by the type system). Deleted ids relocate to a
//!   **permanent tombstone slot** at the end of the compacted region that
//!   always reads as a deleted clause, so a stale ref can never dangle
//!   past the shrunken live region nor name an unrelated clause.
//! * **Shrink-in-slot.** [`ClauseArena::shrink`] rewrites a clause with a
//!   shorter literal array *in place* (the tail bytes of the old slot become
//!   unreachable padding). Growing a clause is not possible in place and the
//!   API refuses it; every in-solver rewrite site only ever shrinks (drops
//!   redundant literals). Shrinking keeps the `ClauseRef` stable, which
//!   watchers and reasons require. (Compaction later re-tightens shrunk
//!   slots to their current length, reclaiming that padding.)
//! * Every byte exposed by the backing `Vec<u64>` is initialized, including
//!   alignment padding. Allocation and tombstone creation clear the last
//!   word before writing the header/literals and increasing the vector length.
//!   Shrink retains initialized bytes; compaction only moves initialized data.
//! * Offsets are `u32`; [`ClauseRef::NULL`] (`u32::MAX`) is reserved. Allocation
//!   validates the whole extent, including room for a compaction tombstone,
//!   before writing. Address-space exhaustion raises an error, never a null ref.
//!
//! # Deleted-flag reads
//!
//! Deletion sets a header flag only. Readers (`get`, `get_mut`) still return
//! the (now-deleted-flagged) clause; callers filter on
//! [`ClauseView::deleted`] exactly like the old `Vec<Clause>` database did
//! with `c.deleted`. Lazy cleanup semantics are therefore unchanged.

#![allow(
    unsafe_code,
    reason = "this is the crate's unsafe module: every block carries a SAFETY comment stating its invariant"
)]

use crate::clause::{ClauseId, ClauseTier};
use crate::literal::Lit;
use crate::prelude::*;

/// Clause reference: byte offset of the clause's slot in the arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ClauseRef(u32);

impl ClauseRef {
    /// The null reference (no clause).
    pub const NULL: Self = Self(u32::MAX);

    /// Create a null reference.
    #[must_use]
    pub const fn null() -> Self {
        Self(u32::MAX)
    }

    /// Check whether this is the null reference.
    #[must_use]
    pub const fn is_null(self) -> bool {
        self.0 == u32::MAX
    }

    /// Raw byte offset (crate-internal).
    pub(super) const fn byte_offset(self) -> usize {
        self.0 as usize
    }

    /// Construct from a raw byte offset (crate-internal). Returns `None` for
    /// offsets that collide with the null encoding, cannot be addressed, or
    /// are not aligned to a slot boundary.
    pub(super) fn from_byte_offset(off: usize) -> Option<Self> {
        if off > MAX_ARENA_BYTES - HEADER_BYTES || !off.is_multiple_of(ALIGN) {
            return None;
        }
        Some(Self(off as u32))
    }
}

const FLAG_DELETED: u8 = 1 << 0;
const FLAG_LEARNED: u8 = 1 << 1;
const TIER_SHIFT: u8 = 4;

/// Per-clause header, exactly 12 bytes, immediately followed by the literal
/// array (so the array starts 4-aligned – `Lit` is `#[repr(transparent)]`
/// over `u32`).
///
/// Widths are matched to their actual consumers, not defaulted to `u32`:
/// * `len: u32` – genuinely large DIMACS clauses exist.
/// * `lbd: u8` – every semantic consumer thresholds at ≤ 10 (tiering) or
///   averages into `u64` stats. Stored saturating at `u8::MAX`; the debug
///   invariant that recomputes an LBD right after learning compares against
///   the clamped value (see `invariants::check_learned_clause_lbd`).
/// * `searched: u8` – CaDiCaL `clause->pos` / Kissat `c->searched` (Gent
///   JAIR'13). Clause index where the last replacement scan started, ≥ 2.
///   Clauses longer than 255 wrap the stored index; the scan still covers
///   the tail via wrap-around. The 12-byte geometry is unchanged.
/// * flags (2 bits) and tier (2 bits) share one byte.
/// * `usage: u8` saturating – the tier-promotion consumers fire at 3 and 10
///   uses; saturation at 255 cannot change any decision those consumers
///   make.
/// * `identity: u32` at offset 8 is the stable allocation ID. Activity is
///   stored in a cold side table under that ID, leaving the 12-byte geometry
///   unchanged (3 literals occupy 24 bytes, 5 literals occupy 32 bytes).
///
/// Alignment: `align(4)` is the whole header's requirement (largest member
/// is a u32); slots still start at multiples of 8 (the buffer is
/// `Vec<u64>` and the stride rounds to 8), so headers are over-aligned in
/// practice and the literal array at `header + 12` is 4-aligned as `Lit`
/// requires.
#[repr(C, align(4))]
#[derive(Clone, Copy)]
struct ClauseHeader {
    len: u32,
    lbd: u8,
    searched: u8,
    flags_tier: u8,
    usage: u8,
    identity: u32,
}

impl ClauseHeader {
    fn new(len: u32, learned: bool) -> Self {
        Self {
            len,
            lbd: 0,
            searched: 2,
            flags_tier: if learned { FLAG_LEARNED } else { 0 },
            usage: 0,
            identity: u32::MAX,
        }
    }

    #[inline]
    fn deleted(self) -> bool {
        (self.flags_tier & FLAG_DELETED) != 0
    }

    #[inline]
    fn learned(self) -> bool {
        (self.flags_tier & FLAG_LEARNED) != 0
    }

    #[inline]
    fn tier(self) -> u32 {
        ((self.flags_tier >> TIER_SHIFT) & 0x3) as u32
    }

    #[inline]
    fn lbd(self) -> u32 {
        self.lbd as u32
    }

    /// Set the LBD, saturating at `u8::MAX` (the stored width).
    #[inline]
    fn set_lbd(&mut self, lbd: u32) {
        self.lbd = lbd.min(u32::from(u8::MAX)) as u8;
    }
}

/// Slot geometry: header size and 8-byte slot stride rounding.
const HEADER_BYTES: usize = core::mem::size_of::<ClauseHeader>();
const ALIGN: usize = 8;
// A byte-offset ref and a Rust allocation must both represent the extent.
const MAX_ARENA_BYTES: usize = if usize::BITS > 32 {
    (u32::MAX as usize / ALIGN) * ALIGN
} else {
    (isize::MAX as usize / ALIGN) * ALIGN
};
// The header has no internal padding: raw typed writes initialize all bytes.
const _: () = assert!(HEADER_BYTES == 12);
const _: () = assert!(core::mem::offset_of!(ClauseHeader, searched) == 5);
const _: () = assert!(core::mem::offset_of!(ClauseHeader, identity) == 8);

/// Validate before reserving or writing. Keep room for the permanent tombstone
/// even when an entirely live arena is compacted. No narrowing conversion may
/// turn an allocation failure into a null ref or a truncated literal array.
#[inline]
fn allocation_extent(start: usize, len: usize) -> Option<(ClauseRef, usize)> {
    let r = ClauseRef::from_byte_offset(start)?;
    if len > u32::MAX as usize {
        return None;
    }
    let payload = len
        .checked_mul(core::mem::size_of::<Lit>())?
        .checked_add(HEADER_BYTES)?;
    let size = payload.checked_add(ALIGN - 1)? / ALIGN * ALIGN;
    let end = start.checked_add(size)?;
    if end > MAX_ARENA_BYTES - slot_size(0) {
        return None;
    }
    Some((r, end))
}

/// Compaction gate: minimum unreachable bytes before a compaction can pay
/// for itself (smaller arenas never reach the [`ClauseArena::should_compact`]
/// gate – sub-64-KiB waste is irrelevant to RSS and not worth a copy).
const COMPACT_MIN_WASTED: usize = 64 * 1024;
/// Compaction gate divisor: garbage must reach `live / COMPACT_WASTE_DIV`
/// before firing. Bounds total copy work at ~`COMPACT_WASTE_DIV`× the bytes
/// ever garbage-collected (see [`ClauseArena::should_compact`]).
///
/// 8 (2026-09-05, was 3): every compaction ends in `shrink_to_fit`, so a
/// tighter gate keeps the arena's *capacity* (Vec doubling overshoot, which
/// RSS pays for) close to live data between reduce rounds – on
/// worker-class instances the measured end-of-run slack was ~220 MB
/// (537 MB cap vs 317 MB live) with waste crossing live/3 only twice in a
/// 30 s solve. Compaction remains trajectory-neutral by construction
/// (ids, bytes and visit orders preserved) at a bounded copy cost of
/// ≤ 8× the collected bytes.
const COMPACT_WASTE_DIV: usize = 8;

/// Growth-slack trim floor: unused capacity below this never pays for the
/// realloc-copy (RSS cares about MiBs, not KiBs).
const TRIM_MIN_SLACK: usize = 16 << 20;
/// Growth-slack trim gate divisor: the Vec-doubling overshoot (capacity −
/// used) must reach `used / TRIM_SLACK_DIV` before a trim fires. With the
/// margin below this bounds total trim-copy work at ~`(1 + margin)·div`×
/// the bytes the database ever retains – see [`ClauseArena::trim_slack`].
const TRIM_SLACK_DIV: usize = 2;
/// Headroom kept by [`ClauseArena::trim_slack`]: the trimmed capacity is
/// `used + used/8`, so ordinary post-trim learning fits without an
/// immediate re-double (which would restore the overshoot the trim just
/// reclaimed, in copy-amortized thrash).
const TRIM_MARGIN_DIV: usize = 8;

#[inline]
fn slot_size(len: usize) -> usize {
    let raw = HEADER_BYTES + len * core::mem::size_of::<Lit>();
    raw.div_ceil(ALIGN) * ALIGN
}

/// Read-only view of one clause in the arena.
///
/// Field reads mirror the old `&Clause` field names (`lits`, `lbd`,
/// `learned`, `deleted`, `tier`, `usage_count`, `activity`) so call sites
/// read identically; mutations go through `ClauseArena` methods.
#[derive(Debug, Clone, Copy)]
pub struct ClauseView<'a> {
    /// The clause's literals.
    pub lits: &'a [Lit],
    /// LBD (Literal Block Distance).
    pub lbd: u32,
    /// Whether this clause was learned during search.
    pub learned: bool,
    /// Whether this clause has been deleted.
    pub deleted: bool,
    /// Tiered-database tier (learned clauses only).
    pub tier: ClauseTier,
    /// Times used in conflict analysis.
    pub usage_count: u32,
    /// Clause activity for the deletion heuristic.
    pub activity: f32,
}

impl ClauseView<'_> {
    /// Number of literals.
    #[must_use]
    pub fn len(&self) -> usize {
        self.lits.len()
    }

    /// Whether the clause is empty (only possible for a degenerate input).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.lits.is_empty()
    }
}

/// The clause arena itself.
#[derive(Clone)]
pub struct ClauseArena {
    /// Backing storage. `u64` elements pin the allocation to 8-byte
    /// alignment; all offsets are byte offsets into this buffer and every
    /// slot starts at a multiple of 8.
    buffer: Vec<u64>,
    /// Activity is cold and indexed by the stable allocation identity.
    activities: Vec<f32>,
    /// All compacted deleted slots share this value, just as the old header did.
    tombstone_activity: f32,
    /// Write position, in bytes (always a multiple of 8). Decreases only in
    /// [`Self::compact`], which synchronously rewrites every outstanding
    /// ref holder.
    pos: usize,
    /// Bytes occupied by deleted (unreachable) slots.
    wasted_bytes: usize,
    /// Slots allocated (live + deleted).
    num_clauses: usize,
    /// Slots deleted.
    num_deleted: usize,
    /// Compactions performed (see [`Self::compact`]).
    compactions: u64,
}

/// Exclusive fixed allocation used throughout ordinary propagation. The
/// lifetime prevents allocation, shrink, deletion or compaction while a scan
/// uses arena offsets; each returned payload borrow ends before the next one.
pub(crate) struct PropagationArena<'a> {
    buffer: &'a mut [u64],
    pos: usize,
    identities: usize,
}

/// One live arena slot: the mutable payload, saved-position byte and
/// immutable stable identity occupy disjoint bytes. Holding this borrow
/// prevents deletion, shrink, allocation and relocation through the arena
/// view. No raw ref can be supplied to `reason`: it belongs to this exact
/// borrowed live clause.
pub(crate) struct LivePropagationClause<'a> {
    lits: &'a mut [Lit],
    identity: &'a u32,
    searched: &'a mut u8,
}

impl LivePropagationClause<'_> {
    #[inline]
    pub(crate) fn lits(&mut self) -> &mut [Lit] {
        self.lits
    }

    #[inline]
    pub(crate) fn reason(&self) -> ClauseId {
        ClauseId::new(*self.identity)
    }

    #[inline]
    pub(crate) fn searched(&self) -> u8 {
        *self.searched
    }

    /// Clause index (≥ 2) where the next replacement scan starts.
    #[inline]
    pub(crate) fn set_searched(&mut self, searched: u8) {
        *self.searched = searched.max(2);
    }
}

/// Tail index where Gent's saved-position scan starts (`clause->pos - 2`).
#[inline]
pub(crate) fn saved_pos_tail_start(searched: u8, tail_len: usize) -> usize {
    let start = (searched as usize).saturating_sub(2);
    if start >= tail_len { 0 } else { start }
}

/// Store a tail index as a header `searched` clause position.
#[inline]
pub(crate) fn saved_pos_store(tail_index: usize) -> u8 {
    (tail_index + 2).min(255) as u8
}

/// First non-false tail literal, resuming at `searched` then wrapping to
/// index 0 (CaDiCaL `clause->pos` / Kissat `c->searched`). `on_probe` runs
/// once per inspected slot.
#[inline]
pub(crate) fn find_saved_pos_hit(
    tail: &[Lit],
    searched: u8,
    mut value_of: impl FnMut(Lit) -> i8,
    mut on_probe: impl FnMut(),
) -> Option<(usize, Lit, i8)> {
    let n = tail.len();
    if n == 0 {
        return None;
    }
    let start = saved_pos_tail_start(searched, n);
    let mut consider = |from: usize, to: usize| -> Option<(usize, Lit, i8)> {
        for (offset, &lit) in tail[from..to].iter().enumerate() {
            on_probe();
            let value = value_of(lit);
            if value >= 0 {
                return Some((from + offset, lit, value));
            }
        }
        None
    };
    consider(start, n).or_else(|| consider(0, start))
}

impl PropagationArena<'_> {
    /// Reborrow a fixed allocation by value. The scan owns these slice
    /// coordinates, so assignment cannot change or invalidate its base.
    #[inline]
    pub(crate) fn reborrow(&mut self) -> PropagationArena<'_> {
        PropagationArena {
            buffer: self.buffer,
            pos: self.pos,
            identities: self.identities,
        }
    }

    /// Same arena-issued/ref-relocation contract as `live_lits_hot`.
    #[inline]
    pub(crate) fn live_clause(&mut self, r: ClauseRef) -> Option<LivePropagationClause<'_>> {
        if r.is_null() {
            return None;
        }
        debug_assert!(r.byte_offset() + HEADER_BYTES <= self.pos);
        // SAFETY: the same arena-issued/ref-relocation invariant as
        // ClauseArena::live_lits_hot. The exclusive slice pins the allocation
        // for this entire pass. A slot is 8-aligned and contains an initialized
        // header; copying it does not borrow any payload.
        let header = unsafe {
            self.buffer
                .as_mut_ptr()
                .cast::<u8>()
                .add(r.byte_offset())
                .cast::<ClauseHeader>()
        };
        let h = unsafe { core::ptr::read(header) };
        debug_assert!(
            h.len as usize
                <= (self.pos - r.byte_offset() - HEADER_BYTES) / core::mem::size_of::<Lit>()
        );
        if h.deleted() {
            return None;
        }
        // Every live identity was initialized by alloc after checking the
        // u32 ID space. Shrink preserves it; compaction copies it with the
        // payload. Only the shared deleted tombstone has an invalid identity,
        // and that slot was excluded by the liveness check above.
        debug_assert!((h.identity as usize) < self.identities);
        // SAFETY: the arena-issued slot has an initialized, aligned header
        // and h.len initialized literals. The shared identity covers header
        // bytes 8..12 and the mutable payload starts at byte 12, so even
        // though they share an allocation word they do not overlap. Both
        // references borrow this exclusive view; no arena access or header
        // mutation can occur until they end. The payload cannot reach back
        // into the header, and the identity is never exposed mutably.
        Some(unsafe {
            LivePropagationClause {
                lits: core::slice::from_raw_parts_mut(header.add(1).cast::<Lit>(), h.len as usize),
                identity: &*core::ptr::addr_of!((*header).identity),
                searched: &mut (*header).searched,
            }
        })
    }
}

/// All allocation and address checks precede any reference mutation.
pub(crate) struct CompactionPlan {
    relocated: Vec<ClauseRef>,
    tomb: ClauseRef,
    old_pos: usize,
    live_bytes: usize,
    live_count: usize,
    tombstoned: usize,
    new_pos: usize,
}

impl CompactionPlan {
    pub(crate) fn relocated(&self) -> &[ClauseRef] {
        &self.relocated
    }
}

impl Default for ClauseArena {
    fn default() -> Self {
        Self::new(0)
    }
}

impl ClauseArena {
    pub(crate) fn propagation(&mut self) -> PropagationArena<'_> {
        PropagationArena {
            buffer: &mut self.buffer,
            pos: self.pos,
            identities: self.activities.len(),
        }
    }

    /// Create an arena whose buffer is pre-allocated to hold at least
    /// `initial_capacity` bytes (rounded up to whole `u64`s).
    #[must_use]
    pub fn new(initial_capacity: usize) -> Self {
        Self {
            buffer: Vec::with_capacity(initial_capacity / ALIGN),
            activities: Vec::new(),
            tombstone_activity: 0.0,
            pos: 0,
            wasted_bytes: 0,
            num_clauses: 0,
            num_deleted: 0,
            compactions: 0,
        }
    }

    /// Pre-reserve `bytes` of backing storage (bulk-load shape only;
    /// untouched pages cost no RSS).  Doubling growth of the ~600 MB a
    /// 25M-clause load needs moves ~1.2 GB through `memmove` plus the
    /// realloc fault storm - one exact reservation from the header-driven
    /// literal count removes it.
    pub(crate) fn reserve_bytes(&mut self, bytes: usize) {
        self.buffer.reserve(bytes.div_ceil(ALIGN));
    }

    fn ensure_capacity(&mut self, end: usize) {
        let need_words = end.div_ceil(ALIGN);
        if need_words > self.buffer.len() {
            self.buffer.reserve(need_words - self.buffer.len());
        }
    }

    #[inline]
    fn header_ptr(&self, r: ClauseRef) -> *const ClauseHeader {
        // SAFETY: `self.pos` is a multiple of 8 and never exceeds the buffer
        // length; every stored ref was produced by `alloc` at a valid slot
        // boundary, and the buffer base is 8-aligned (`Vec<u64>`).
        unsafe {
            self.buffer
                .as_ptr()
                .cast::<u8>()
                .add(r.byte_offset())
                .cast::<ClauseHeader>()
        }
    }

    #[inline]
    fn header_ptr_mut(&mut self, r: ClauseRef) -> *mut ClauseHeader {
        // SAFETY: as `header_ptr`; the mutable borrow of `self.buffer`
        // through `as_mut_ptr` is exclusive for the call's duration.
        unsafe {
            self.buffer
                .as_mut_ptr()
                .cast::<u8>()
                .add(r.byte_offset())
                .cast::<ClauseHeader>()
        }
    }

    #[inline]
    fn lits_ptr(header: *const ClauseHeader) -> *const Lit {
        // SAFETY: literals are laid out immediately after the header; the
        // combined slot is 8-aligned, so the literal array is 4-aligned
        // (`Lit` is `#[repr(transparent)]` over `u32`).
        unsafe { header.add(1).cast::<Lit>() }
    }

    #[inline]
    fn lits_ptr_mut(header: *mut ClauseHeader) -> *mut Lit {
        // SAFETY: as `lits_ptr`, through a mutable header pointer.
        unsafe { header.add(1).cast::<Lit>() }
    }

    /// Read-only view of the clause at `r`, or `None` if `r` is null/out of
    /// range. Deleted clauses are still returned (flagged) – callers filter,
    /// matching the old database's semantics.
    #[must_use]
    pub fn get(&self, r: ClauseRef) -> Option<ClauseView<'_>> {
        if r.is_null() || r.byte_offset() + HEADER_BYTES > self.pos {
            return None;
        }
        let hp = self.header_ptr(r);
        // SAFETY: `hp` points at a live slot's header within the buffer;
        // read by value (the header is `Copy`) so no borrow is held.
        let h = unsafe { core::ptr::read(hp) };
        if h.len as usize
            > (self.pos - r.byte_offset() - HEADER_BYTES) / core::mem::size_of::<Lit>()
        {
            // Corrupt length (cannot happen through the API; refuse rather
            // than fabricate a slice).
            return None;
        }
        let lits: &[Lit] =
            unsafe { core::slice::from_raw_parts(Self::lits_ptr(hp), h.len as usize) };
        Some(ClauseView {
            lits,
            lbd: u32::from(h.lbd),
            learned: h.learned(),
            deleted: h.deleted(),
            tier: ClauseTier::from_u32(h.tier()),
            usage_count: u32::from(h.usage),
            activity: self.activity_at(h.identity)?,
        })
    }

    /// Append a new clause and return its reference.
    ///
    /// The reference is fresh – slots are never reused (see module docs) –
    /// so a returned `ClauseRef` names this clause until the arena is
    /// dropped or compacted (compaction rewrites the owning refs table).
    ///
    /// # Panics
    /// Panics before mutation if the arena's address space is exhausted.
    pub fn alloc(&mut self, lits: &[Lit], learned: bool) -> ClauseRef {
        if lits.is_empty() {
            #[cfg(feature = "std")]
            tracing::debug!("ARENA-FORENSIC: alloc(empty) called");
            debug_assert!(false, "alloc of empty");
        }
        let start = self.pos;
        let Some((r, end)) = allocation_extent(start, lits.len()) else {
            panic!("clause arena address space exhausted or invalid allocation extent");
        };
        assert!(
            self.activities.len() < u32::MAX as usize,
            "clause identity space exhausted"
        );
        self.ensure_capacity(end);
        self.activities.reserve(1);

        let mut header = ClauseHeader::new(lits.len() as u32, learned);
        header.identity = self.activities.len() as u32;
        self.activities.push(0.0);
        // SAFETY: `ensure_capacity` reserved room for [start, end); writing
        // the header and literals initializes the payload. Clearing the last
        // aligned word first also initializes any trailing slot padding:
        // exposing partially initialized u64s via `set_len` would be UB,
        // including when the derived Clone reads the whole buffer. The
        // padding-free header and transparent-u32 literals cover every other
        // byte. Each allocation extends `pos` by a whole aligned slot.
        unsafe {
            self.buffer.as_mut_ptr().add(end / ALIGN - 1).write(0);
            let base = self.buffer.as_mut_ptr().cast::<u8>().add(start);
            (base as *mut ClauseHeader).write(header);
            core::ptr::copy_nonoverlapping(
                lits.as_ptr(),
                base.add(HEADER_BYTES) as *mut Lit,
                lits.len(),
            );
            self.buffer.set_len(end / ALIGN);
        }

        self.pos = end;
        self.num_clauses += 1;
        r
    }

    /// Mark the clause at `r` deleted (idempotent). The slot is *not*
    /// reclaimed.
    pub fn delete(&mut self, r: ClauseRef) {
        let Some(h) = self.read_header(r) else { return };
        if h.deleted() {
            return;
        }
        // SAFETY: `r` validated by `read_header`; flag write.
        unsafe {
            (*self.header_ptr_mut(r)).flags_tier |= FLAG_DELETED;
        }
        self.num_deleted += 1;
        self.wasted_bytes += slot_size(h.len as usize);
    }

    /// Read the header at `r` by value, after validating the slot is in the
    /// live region. `None` for null/out-of-range refs or a corrupt length.
    fn read_header(&self, r: ClauseRef) -> Option<ClauseHeader> {
        if r.is_null() || r.byte_offset() + HEADER_BYTES > self.pos {
            return None;
        }
        // SAFETY: within the live region, at a slot boundary written by
        // `alloc`; reading by value holds no borrow.
        let h = unsafe { core::ptr::read(self.header_ptr(r)) };
        if h.len as usize
            > (self.pos - r.byte_offset() - HEADER_BYTES) / core::mem::size_of::<Lit>()
        {
            return None;
        }
        Some(h)
    }

    /// Header of the slot at byte offset `off`, read from `base` (the
    /// buffer holding the slot), validated against the live region
    /// `[0, arena_end)`: the header must lie fully inside it and the
    /// declared literal array must fit between the header and the region
    /// end – the same bound every arena read applies (`get`/`read_header`).
    /// `None` for out-of-range offsets or a length that would cross the
    /// region – refuse rather than trust a fabricated length.
    ///
    /// SAFETY: `base` must point at the buffer that holds a slot starting
    /// at `off`, and `[base, base + arena_end)` must be initialised.
    #[inline]
    unsafe fn header_in_extent(
        base: *const u8,
        off: usize,
        arena_end: usize,
    ) -> Option<ClauseHeader> {
        if !off.is_multiple_of(ALIGN) || off > arena_end || HEADER_BYTES > arena_end - off {
            return None;
        }
        // SAFETY: caller contract; reading by value holds no borrow.
        let h = unsafe { core::ptr::read(base.add(off).cast::<ClauseHeader>()) };
        if h.len as usize > (arena_end - off - HEADER_BYTES) / core::mem::size_of::<Lit>() {
            return None;
        }
        Some(h)
    }

    /// Amortization gate for [`Self::compact`], checked every reduce round
    /// (the cadical/kissat shape: garbage collection is part of reduce, and
    /// the gate keeps it amortized O(1) per byte of garbage).
    ///
    /// Fires when the unreachable bytes reach the 64-KiB minimum *and*
    /// at least a third of the live data (garbage ≥ live/3): after a
    /// compaction at least `live/3` bytes must therefore be deleted before
    /// the next one can fire, so the total copy work over a whole run is
    /// bounded by ~3× the bytes ever garbage-collected – never per-conflict.
    /// `wasted_bytes` counts deleted slots only; the shrink padding a
    /// compaction also reclaims is unaccounted (shrink is rare next to
    /// deletion), so the true reclaim can only exceed the gate's estimate.
    #[must_use]
    pub fn should_compact(&self) -> bool {
        self.wasted_bytes >= COMPACT_MIN_WASTED
            && self.wasted_bytes >= (self.pos - self.wasted_bytes) / COMPACT_WASTE_DIV
    }

    /// Gate for [`Self::trim_slack`]: the buffer's unused capacity (the
    /// `Vec` doubling overshoot that RSS pays for but no clause lives in)
    /// has reached `TRIM_MIN_SLACK` and `used / TRIM_SLACK_DIV`.
    ///
    /// Compaction's `shrink_to_fit` already tightens the buffer whenever
    /// garbage collection fires, but between compactions the database can
    /// *shrink* (mass deletion whose waste stays under the compaction gate)
    /// or a doubling can land just before a stable phase: on worker-class
    /// instances the measured end-of-run slack was ~220 MB (537 MB
    /// capacity vs 317 MB live) without ever re-triggering compaction.
    /// RSS holds the capacity, not the live bytes, so that overshoot is the
    /// single largest recoverable block on the walk-round peak.
    #[must_use]
    pub fn should_trim_slack(&self) -> bool {
        let cap = self.buffer.capacity() * ALIGN;
        let slack = cap.saturating_sub(self.pos);
        slack >= TRIM_MIN_SLACK && slack * TRIM_SLACK_DIV >= cap - slack
    }

    /// Realloc the buffer down to `used + used/TRIM_MARGIN_DIV` bytes.
    ///
    /// Trajectory-neutral by construction: clause bytes, offsets and ids
    /// are untouched (`ClauseRef`s are byte offsets, not pointers, so the
    /// realloc invalidates nothing), only the capacity changes. Amortized
    /// against regrowth: after a trim the next doubling needs
    /// `used/8` fresh bytes, so the copy-per-growth-byte ratio is bounded
    /// (see `TRIM_MARGIN_DIV`); the gate in [`Self::should_trim_slack`]
    /// keeps it from firing on every reduce round.
    pub fn trim_slack(&mut self) {
        if !self.should_trim_slack() {
            return;
        }
        let target_words = self.pos.div_ceil(ALIGN) + self.pos / (ALIGN * TRIM_MARGIN_DIV);
        self.buffer.shrink_to(target_words);
    }

    /// Relocate every live clause downward in place (kissat-style) and
    /// reclaim deleted slots *and* shrink padding. This is the real
    /// implementation of the compaction the reduce loop has always called
    /// (it was an empty stub until 2026-09; see
    /// `agent/memory/studies/2026-09-01-standing-vs-kissat-gap-decomposition.md`).
    ///
    /// * `slots` must list **every** slot the database has ever allocated,
    ///   indexed by clause id – the database's `refs` table is exactly
    ///   this. Live entries' offsets are strictly ascending in id order
    ///   (debug-asserted below); deleted entries may hold any earlier
    ///   tombstone offset. Walking the buffer by recomputed strides
    ///   instead would be unsound: a slot's physical size is fixed at
    ///   allocation while `shrink` lowers `len` (the stride-desync bug
    ///   documented on [`Self::scale_activity`]).
    /// * On return `slots[i]` holds the clause's **new** ref if it was
    ///   live, or the tombstone ref if it was deleted. Invalid refs and
    ///   unsorted/overlapping live slots panic during preflight, before
    ///   relocation. The database uses prepare/apply so watchers can be
    ///   rewritten through the plan before their old headers are overwritten.
    ///
    /// The compacted region ends with a permanent **tombstone slot** (a
    /// `len == 0`, deleted-flagged header) so a stale ref always lands on a
    /// readable deleted clause; live clauses precede it in slot order,
    /// re-tightened to their current length (a 4→3 shrink's 8 bytes of
    /// padding are reclaimed). Clause contents, ids and relative order are
    /// untouched, so the solver's trajectory is preserved exactly – only
    /// physical addresses change.
    ///
    /// The sweep is **in place**, kissat-style (`collect.c`'s src/dst
    /// pointers): placing the tombstone at the *end* makes every live
    /// clause's new offset ≤ its old offset (deleted bytes only ever
    /// precede it), so clauses are `memmove`d down within the existing
    /// buffer. A temporary 4-byte destination per historical slot allows
    /// watchers to relocate before their old headers disappear; there is no
    /// duplicate clause arena. Its allocation is completed before mutation.
    /// The arena tail is returned with `shrink_to_fit`; cold activities remain
    /// indexed by stable historical IDs and are included in memory statistics.
    pub fn compact(&mut self, slots: &mut [ClauseRef]) -> CompactSummary {
        let plan = self.prepare_compaction(slots);
        self.apply_compaction(slots, plan)
    }

    pub(crate) fn prepare_compaction(&mut self, slots: &[ClauseRef]) -> CompactionPlan {
        let old_pos = self.pos;
        let tombstone_bytes = slot_size(0);

        // Pass 1 (read-only): classify every entry and measure the
        // compacted size (live clauses re-tightened to their current
        // lengths). Validation is the same bound every arena read uses
        // (`get`/`read_header`: header inside the live region, declared
        // literal array fitting between the header and `pos`) – a `slots`
        // entry that fails it raises an error before any mutation. Deleted
        // headers (including a previous compaction's tombstone) relocate to
        // the new tombstone rather than being copied.
        //
        // Debug invariant carried through this scan: the **live** entries'
        // offsets are strictly ascending in id order (ids are handed out in
        // allocation order, `alloc` only appends, and every compaction
        // relocates live clauses preserving that order).
        let mut live_bytes = 0usize;
        let mut live_count = 0usize;
        let mut tombstoned = 0usize;
        let mut prev_live_end = 0usize;
        let mut relocated = Vec::with_capacity(slots.len());
        // SAFETY: `self.buffer` holds every real slot listed in `slots`;
        // reads only, before any in-place write.
        let base = self.buffer.as_ptr().cast::<u8>();
        for slot in slots.iter() {
            let off = slot.byte_offset();
            match unsafe { Self::header_in_extent(base, off, old_pos) } {
                Some(h) if !h.deleted() => {
                    assert!(
                        prev_live_end <= off,
                        "live slots must be ordered and nonoverlapping"
                    );
                    prev_live_end = off + slot_size(h.len as usize);
                    let Some(end) = live_bytes.checked_add(slot_size(h.len as usize)) else {
                        panic!("compacted clause arena size overflow");
                    };
                    assert!(end <= old_pos, "compaction cannot enlarge the live region");
                    let Some(r) = ClauseRef::from_byte_offset(live_bytes) else {
                        panic!("invalid planned relocation");
                    };
                    relocated.push(r);
                    live_bytes = end;
                    live_count += 1;
                }
                Some(_) => {
                    tombstoned += 1;
                    relocated.push(ClauseRef::null());
                }
                None => panic!("invalid clause reference during arena compaction"),
            }
        }

        // Pass 2 (in place): every live clause moves to
        // `dst = Σ slot_size(len)` over the live clauses before it, which is
        // ≤ its current offset (deleted bytes only ever precede it) – a
        // downward `memmove` inside the existing buffer, so the peak
        // footprint is never exceeded.
        let tomb_off = live_bytes;
        let Some(tomb) = ClauseRef::from_byte_offset(tomb_off) else {
            panic!("clause arena tombstone offset is not representable");
        };
        let Some(new_pos) = tomb_off.checked_add(tombstone_bytes) else {
            panic!("clause arena tombstone extent overflow");
        };
        assert!(
            new_pos <= MAX_ARENA_BYTES,
            "clause arena address space exhausted"
        );
        // Reserve before relocation, so allocation failure leaves refs intact.
        self.ensure_capacity(new_pos);
        for r in &mut relocated {
            if r.is_null() {
                *r = tomb;
            }
        }
        CompactionPlan {
            relocated,
            old_pos,
            live_bytes,
            live_count,
            tombstoned,
            new_pos,
            tomb,
        }
    }

    /// Apply a validated plan after all external references have been rewritten.
    /// Preparation performed all allocation and checked the source extents.
    pub(crate) fn apply_compaction(
        &mut self,
        slots: &mut [ClauseRef],
        plan: CompactionPlan,
    ) -> CompactSummary {
        let CompactionPlan {
            relocated,
            old_pos,
            live_bytes,
            live_count,
            tombstoned,
            new_pos,
            tomb,
        } = plan;
        let tomb_off = tomb.byte_offset();
        let tombstone_bytes = slot_size(0);
        let mut dst = 0usize;
        // SAFETY: within one call, `base` stays valid (no reallocation).
        // When slot i is processed, the bytes at `[off_i, off_i + bytes)`
        // are untouched by earlier copies (each copy i' < i ended at
        // `dst_{i'+1} ≤ off_i`), so its header read is sound; the copy
        // itself uses `ptr::copy` because `[dst, dst+bytes)` may overlap
        // `[off, off+bytes)` when the gap is smaller than the slot.
        let base = self.buffer.as_mut_ptr().cast::<u8>();
        unsafe {
            for (slot, destination) in slots.iter_mut().zip(relocated) {
                if destination == tomb {
                    *slot = tomb;
                    continue;
                }
                let off = slot.byte_offset();
                let Some(hdr) = Self::header_in_extent(base, off, old_pos) else {
                    panic!("validated clause reference became invalid during compaction");
                };
                let bytes = HEADER_BYTES + hdr.len as usize * core::mem::size_of::<Lit>();
                assert!(
                    dst <= off && dst <= live_bytes && bytes <= live_bytes - dst,
                    "clause relocation exceeds its validated extent"
                );
                core::ptr::copy(base.add(off).cast::<u8>(), base.add(dst), bytes);
                let Some(relocated) = ClauseRef::from_byte_offset(dst) else {
                    panic!("validated clause relocation is not representable");
                };
                *slot = relocated;
                dst += slot_size(hdr.len as usize);
            }
            debug_assert_eq!(dst, live_bytes, "pass-1 measurement must equal the copy");

            // Existing destination bytes (including shrink padding) were
            // already initialized. The tombstone may extend the Vec into
            // spare capacity, so clear its last word before the header write.
            self.buffer.as_mut_ptr().add(new_pos / ALIGN - 1).write(0);
            let base = self.buffer.as_mut_ptr().cast::<u8>();
            let mut h = ClauseHeader::new(0, false);
            h.flags_tier = FLAG_DELETED;
            base.add(tomb_off).cast::<ClauseHeader>().write(h);
            self.buffer.set_len(new_pos / ALIGN);
        }

        self.pos = new_pos;
        self.tombstone_activity = 0.0;
        // Return the freed tail to the allocator (glibc splits the arena's
        // mmap in place; small brk-backed buffers may keep their capacity,
        // which is irrelevant at those sizes).
        self.buffer.truncate(self.pos / ALIGN);
        self.buffer.shrink_to_fit();
        self.num_clauses = live_count + 1; // + the tombstone slot
        self.num_deleted = 1; // the tombstone
        self.wasted_bytes = tombstone_bytes;
        self.compactions += 1;

        CompactSummary {
            live: live_count,
            tombstoned,
            old_bytes: old_pos,
            new_bytes: self.pos,
            tombstone_offset: tomb_off as u32,
        }
    }

    /// Rewrite a live clause with a shorter or equal literal array in place.
    /// References remain valid. Growth, invalid or deleted slots are refused.
    /// Diagnostic: the saved watch-position cache at `r`.
    pub fn searched_of(&self, r: ClauseRef) -> Option<u8> {
        self.read_header(r).map(|h| h.searched)
    }

    /// Rewrite a live clause with a shorter or equal literal array.
    pub fn shrink(&mut self, r: ClauseRef, new_lits: &[Lit]) -> bool {
        #[cfg(feature = "std")]
        if let Some(want) = crate::env_flags::cwrite_target()
            && self.live_identity(r).index() == want as usize
        {
            use std::fmt::Write as _;
            let mut ls = String::new();
            for &l in new_lits {
                let _ = write!(ls, "{} ", l.code());
            }
            tracing::debug!(
                "[cwrite op={}] shrink id={} lits={}",
                crate::mut_trace::next_op(),
                want,
                ls
            );
        }
        let Some(h) = self.read_header(r) else {
            return false;
        };
        if h.deleted() || new_lits.len() > h.len as usize {
            return false;
        }
        if new_lits.is_empty() {
            #[cfg(feature = "std")]
            tracing::debug!("ARENA-FORENSIC: shrink(id -> empty) called");
            debug_assert!(false, "shrink to empty");
        }
        // SAFETY: `r` validated; writing at most `new_lits.len()` literals
        // over an array that holds `v.lits.len() >= new_lits.len()`.
        unsafe {
            let hp = self.header_ptr_mut(r);
            core::ptr::copy_nonoverlapping(
                new_lits.as_ptr(),
                Self::lits_ptr_mut(hp),
                new_lits.len(),
            );
            (*hp).len = new_lits.len() as u32;
            // cadical `shrink_clause` parity: clamp the glue of a redundant
            // clause to `min(new_size - 1, glue)` on every in-place shrink.
            // The LBD is a tiering/quality metric only, but the stored value
            // must satisfy `lbd <= len - 1` (distinct decision levels of the
            // surviving literals cannot exceed their count) – an in-place
            // rewrite that drops literals (ELS substitution, subsume
            // strengthening, vivification) leaves a stale, now-too-large LBD
            // behind otherwise, which the debug invariant
            // `check_learned_clause_lbd` flags and tier promotion mis-reads.
            let new_lbd = (*hp).lbd().min(new_lits.len().saturating_sub(1) as u32);
            (*hp).set_lbd(new_lbd);
            // cadical `shrink_clause`: only reset the saved watch position
            // when it would fall off the shortened tail.
            if u32::from((*hp).searched) >= new_lits.len() as u32 {
                (*hp).searched = 2;
            }
        }
        true
    }

    /// Swap literals `i` and `j` of the clause at `r`.
    pub fn swap_lits(&mut self, r: ClauseRef, i: usize, j: usize) {
        #[cfg(feature = "std")]
        if let Some(want) = crate::env_flags::cwrite_target()
            && self.live_identity(r).index() == want as usize
        {
            tracing::debug!(
                "[cwrite op={}] swap_lits id={} i={} j={}",
                crate::mut_trace::next_op(),
                want,
                i,
                j
            );
        }
        let Some(v) = self.get(r) else { return };
        if i >= v.lits.len() || j >= v.lits.len() || i == j {
            return;
        }
        // SAFETY: `r` validated; both indices in range.
        unsafe {
            let lp = Self::lits_ptr_mut(self.header_ptr_mut(r));
            core::ptr::swap(lp.add(i), lp.add(j));
        }
    }

    /// Mutable access to the clause's literals, for in-place algorithms
    /// (sorting, scan-and-swap in propagation).
    ///
    /// The slice's length is the clause's *current* length. Shrinking
    /// through this slice is impossible (it is a view, not ownership);
    /// use [`ClauseArena::shrink`].
    #[must_use]
    pub fn lits_mut(&mut self, r: ClauseRef) -> Option<&mut [Lit]> {
        let h = self.read_header(r)?;
        // SAFETY: `r` validated by `read_header`; `len` was written by
        // `alloc`/`shrink` and the literal array has that many initialised
        // elements (any tail of a shrunk slot is unreachable).
        Some(unsafe {
            core::slice::from_raw_parts_mut(
                Self::lits_ptr_mut(self.header_ptr_mut(r)),
                h.len as usize,
            )
        })
    }

    /// Set the LBD of the clause at `r`. Values above `u8::MAX` saturate –
    /// every consumer thresholds at ≤ 10 or averages into `u64` stats.
    pub fn set_lbd(&mut self, r: ClauseRef, lbd: u32) {
        if self.read_header(r).is_some() {
            // SAFETY: `r` validated by `get`.
            unsafe {
                (*self.header_ptr_mut(r)).lbd = lbd.min(u32::from(u8::MAX)) as u8;
            }
        }
    }

    /// Set the usage counter (reduce-round decay under the used-shield).
    pub fn set_usage(&mut self, r: ClauseRef, usage: u32) {
        if self.read_header(r).is_none() {
            return;
        }
        // SAFETY: `r` validated by `read_header`.
        let hp = self.header_ptr_mut(r);
        unsafe {
            (*hp).usage = usage.min(u32::from(u8::MAX)) as u8;
        }
    }

    /// Set the tier of the clause at `r`.
    pub fn set_tier(&mut self, r: ClauseRef, tier: ClauseTier) {
        if self.read_header(r).is_some() {
            // SAFETY: `r` validated by `get`.
            unsafe {
                (*self.header_ptr_mut(r)).flags_tier = ((*self.header_ptr_mut(r)).flags_tier
                    & !(0x3 << TIER_SHIFT))
                    | ((tier as u8) << TIER_SHIFT);
            }
        }
    }

    /// Resolve a live slot's stable allocation identity. Only propagation
    /// reasons need this load; blocker hits and watch movement do not.
    #[inline]
    pub(crate) fn live_identity(&self, r: ClauseRef) -> ClauseId {
        match self.read_header(r) {
            Some(h) if !h.deleted() && (h.identity as usize) < self.activities.len() => {
                ClauseId::new(h.identity)
            }
            _ => panic!("a propagation reason must name a live arena clause"),
        }
    }

    #[inline]
    fn activity_at(&self, identity: u32) -> Option<f32> {
        if identity == u32::MAX {
            Some(self.tombstone_activity)
        } else {
            // A foreign or malformed reference is refused, as in get's
            // existing null/extent validation. Never index it unchecked.
            self.activities.get(identity as usize).copied()
        }
    }

    fn activity_mut(&mut self, r: ClauseRef) -> Option<&mut f32> {
        let identity = self.read_header(r)?.identity;
        if identity == u32::MAX {
            Some(&mut self.tombstone_activity)
        } else {
            self.activities.get_mut(identity as usize)
        }
    }

    /// Set the activity of the clause at `r`.
    pub fn set_activity(&mut self, r: ClauseRef, activity: f32) {
        if let Some(value) = self.activity_mut(r) {
            *value = activity;
        }
    }

    /// Clear the learned flag, promoting the clause to an original (cadical
    /// `subsume_clause`'s promotion rule; see `subsume.rs`).
    ///
    /// Deliberately does **not** touch the arena's live-original/learned
    /// accounting: the previous implementation flipped `Clause::learned`
    /// without adjusting `ClauseDatabase`'s counters either, and
    /// `reduce_clause_database` iterates `learned_clause_ids`, not the
    /// counters.
    pub fn clear_learned(&mut self, r: ClauseRef) {
        if let Some(h) = self.read_header(r)
            && h.learned()
        {
            // SAFETY: `r` validated by `get`.
            unsafe {
                (*self.header_ptr_mut(r)).flags_tier &= !FLAG_LEARNED;
            }
        }
    }

    /// Increment the usage count (saturating at `u8::MAX`) and return the
    /// new value. The tier-promotion consumers fire at 3 and 10 uses;
    /// saturation cannot change any decision they make.
    pub fn bump_usage(&mut self, r: ClauseRef) -> u32 {
        if self.read_header(r).is_none() {
            return 0;
        }
        // SAFETY: `r` validated by `read_header`.
        let hp = self.header_ptr_mut(r);
        unsafe {
            (*hp).usage = (*hp).usage.saturating_add(1);
            u32::from((*hp).usage)
        }
    }

    /// Reset the usage counter to zero.
    pub fn reset_usage(&mut self, r: ClauseRef) {
        if self.read_header(r).is_some() {
            // SAFETY: `r` validated by `read_header`.
            unsafe {
                (*self.header_ptr_mut(r)).usage = 0;
            }
        }
    }

    /// Read the usage count.
    #[must_use]
    pub fn usage_count(&self, r: ClauseRef) -> u32 {
        self.get(r).map_or(0, |v| v.usage_count)
    }

    /// Hot-path variant of [`Self::live_lits_mut`] for the propagation
    /// scan: identical semantics (null → `None`, deleted → `None`, live →
    /// the literal slice), with the region-arithmetic validation moved to
    /// `debug_assert!`s.
    ///
    /// Hot-path live clause for propagation: literals, saved watch position
    /// and stable identity. Region-arithmetic validation lives in
    /// `debug_assert!`s.
    ///
    /// Release elision argument: `self.pos` is written only by `alloc`
    /// (`self.pos = end`, monotonic) and by `compact` (`self.pos = dst`,
    /// shrinking) – and a compaction **synchronously rewrites every
    /// outstanding ref holder** (the `refs` table, then each watcher's `.r`;
    /// watchers are the only `ClauseRef` holders outside the database, an
    /// audit enforced by the privacy of the inner offset). A `ClauseRef`
    /// this arena has handed out therefore still names its clause after a
    /// compaction – live clauses at their new offset, deleted clauses at
    /// the permanent tombstone slot (the end of the compacted region),
    /// which is always inside the live region and always deleted-flagged.
    /// The elided checks
    /// (`byte_offset + HEADER_BYTES > pos` and the len-in-region bound) can
    /// therefore only fire on a *fabricated* ref, which no production caller
    /// constructs (watchers carry refs from `alloc`/`relocate_refs`; the
    /// only semantic liveness condition is the deleted flag, which is
    /// checked – it arrives free with the header load this function must do
    /// anyway).  Measured 2026-08-21: the validated path's arithmetic was
    /// the bulk of the ~10 % `read_header` bucket in the noL propagate
    /// profile.
    #[inline]
    pub(crate) fn live_clause_hot(&mut self, r: ClauseRef) -> Option<LivePropagationClause<'_>> {
        if r.is_null() {
            return None;
        }
        debug_assert!(r.byte_offset() + HEADER_BYTES <= self.pos);
        let header = self.header_ptr_mut(r);
        // SAFETY: same arena-issued/ref-relocation contract as `live_lits_hot`.
        let h = unsafe { core::ptr::read(header) };
        debug_assert!(
            h.len as usize
                <= (self.pos - r.byte_offset() - HEADER_BYTES) / core::mem::size_of::<Lit>()
        );
        if h.deleted() {
            return None;
        }
        debug_assert!((h.identity as usize) < self.activities.len());
        Some(unsafe {
            LivePropagationClause {
                lits: core::slice::from_raw_parts_mut(header.add(1).cast::<Lit>(), h.len as usize),
                identity: &*core::ptr::addr_of!((*header).identity),
                searched: &mut (*header).searched,
            }
        })
    }

    /// Literal slice of a live clause, addressing the slot directly.
    #[inline]
    pub fn live_lits_hot(&mut self, r: ClauseRef) -> Option<&mut [Lit]> {
        self.live_clause_hot(r).map(|live| live.lits)
    }

    /// Mutable literal slice for a **live** (non-deleted) clause, or `None`.
    /// Single header read validates both the slot and the deleted flag –
    /// this is the propagation hot path's entry point.
    #[must_use]
    pub fn live_lits_mut(&mut self, r: ClauseRef) -> Option<&mut [Lit]> {
        let h = self.read_header(r)?;
        if h.deleted() {
            return None;
        }
        // SAFETY: `r` validated by `read_header`; the literal array holds
        // `h.len` initialised elements (a shrunk slot's tail is unreachable).
        Some(unsafe {
            core::slice::from_raw_parts_mut(
                Self::lits_ptr_mut(self.header_ptr_mut(r)),
                h.len as usize,
            )
        })
    }

    /// Whether the clause at `r` exists and is deleted. Invalid refs read as
    /// not-deleted (callers pair this with `get`/`live_lits_mut`, which
    /// already refuse invalid refs).
    #[must_use]
    pub fn is_deleted(&self, r: ClauseRef) -> bool {
        self.read_header(r).is_some_and(|h| h.deleted())
    }

    /// Bump the clause's cold activity score, preserving f32 rounding.
    pub fn add_activity(&mut self, r: ClauseRef, inc: f32) {
        if let Some(value) = self.activity_mut(r) {
            *value += inc;
        }
    }

    /// Multiply one clause's activity by `factor` (read-modify-write of the
    /// header field).
    ///
    /// Deliberately per-ref: the *previous* implementation walked the buffer
    /// slot-by-slot, recomputing each stride as `slot_size(current_len)` –
    /// but a clause's physical slot size is fixed at **allocation** while
    /// `shrink` later lowers `len`, so after a 4→3 literal shrink (stride
    /// 32→24) the walk desynchronized from the real layout, landed
    /// mid-slot, and "scaled an activity" 8 bytes past a bogus offset –
    /// reading a real clause's `len` field as a denormal `f32` and
    /// multiplying it by the rescale factor, underflowing to an exact zero
    /// bit pattern (caught by a gdb watchpoint on the zeroed field; the
    /// bogus-offset write came from `live_offs`). The authoritative slot
    /// list is the database's `refs` table, which never desynchronizes;
    /// memory-walking by recomputed strides is unsound by construction and
    /// this API is the replacement.
    pub fn scale_activity(&mut self, r: ClauseRef, factor: f32) {
        let Some(h) = self.read_header(r) else { return };
        if h.deleted() {
            return;
        }
        if let Some(value) = self.activities.get_mut(h.identity as usize) {
            *value *= factor;
        }
    }

    /// Arena memory statistics.
    #[must_use]
    pub fn stats(&self) -> MemoryStats {
        MemoryStats {
            total_bytes: self.buffer.capacity() * ALIGN + self.activities.capacity() * 4,
            activity_bytes: self.activities.capacity() * 4,
            used_bytes: self.pos,
            wasted_bytes: self.wasted_bytes,
            num_clauses: self.num_clauses,
            num_deleted: self.num_deleted,
            compactions: self.compactions,
        }
    }
}

impl ClauseTier {
    /// Header code → tier. Unknown codes degrade to `Local` (the least
    /// privileged tier – deletion-friendliest – so a corrupt code never
    /// earns a clause permanent retention it did not pay for).
    fn from_u32(code: u32) -> Self {
        match code {
            1 => Self::Core,
            2 => Self::Mid,
            _ => Self::Local,
        }
    }
}

// The header must stay exactly 12 bytes: the slot-density arithmetic this
// module exists for (24 bytes for a 3-literal clause, 32 for a 5-literal
// one, two ternaries per cache line) is pinned by tests below.
const _: () = assert!(core::mem::size_of::<ClauseHeader>() == 12);

/// Memory usage statistics.
#[derive(Debug, Clone)]
pub struct MemoryStats {
    /// Total allocated bytes, including cold activity storage.
    pub total_bytes: usize,
    /// Allocation retained by the stable-ID activity side table.
    pub activity_bytes: usize,
    /// Bytes currently in use.
    pub used_bytes: usize,
    /// Bytes wasted by deleted clauses.
    pub wasted_bytes: usize,
    /// Number of active clauses.
    pub num_clauses: usize,
    /// Number of deleted clauses.
    pub num_deleted: usize,
    /// Compactions performed (slots reclaimed + re-tightened).
    pub compactions: u64,
}

/// What one [`ClauseArena::compact`] reclaimed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactSummary {
    /// Live clauses relocated.
    pub live: usize,
    /// Deleted slots whose `refs` entries became the tombstone.
    pub tombstoned: usize,
    /// Live-region bytes before (old `pos`).
    pub old_bytes: usize,
    /// Live-region bytes after (tombstone included).
    pub new_bytes: usize,
    /// Byte offset of the permanent deleted-clause tombstone (the end of
    /// the compacted region); deleted ids relocate here.
    pub tombstone_offset: u32,
}

impl MemoryStats {
    /// Memory efficiency (live bytes / total bytes).
    #[must_use]
    pub fn efficiency(&self) -> f64 {
        if self.total_bytes == 0 {
            return 1.0;
        }
        (self.used_bytes - self.wasted_bytes) as f64 / self.total_bytes as f64
    }

    /// Fraction of used bytes that is unreachable (deleted slots).
    #[must_use]
    pub fn waste_ratio(&self) -> f64 {
        if self.used_bytes == 0 {
            return 0.0;
        }
        self.wasted_bytes as f64 / self.used_bytes as f64
    }
}

#[cfg(test)]
mod initialization_tests;

#[cfg(test)]
mod tests;
