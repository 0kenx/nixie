//! Proof manager – faithful port of `proof.hpp` / `proof.cpp` / `proof.rs`.
//!
//! [`Proof`] is the central dispatcher: the solver reports every proof event
//! (original/derived/deleted clause, status, conclusion, in-place clause
//! rewriting via flush/strengthen, …) to it, and it fans the event out to
//! every attached [`Tracer`] (DRAT/LRAT file tracers). This is the single
//! choke-point design from upstream.
//!
//! In nixie-sat internal literals are external (DIMACS) literals – there is no
//! `External` variable-mapping layer – so clauses pass through verbatim.
//!
//! # Clause-ID ownership
//!
//! The monotonic clause-id counter lives in the *solver* (it is shared with
//! the LRAT chain builders and the unit-clause id table). The in-place clause
//! rewriting helpers ([`Proof::flush_clause`], [`Proof::strengthen_clause`],
//! [`Proof::otfs_strengthen_clause`]) therefore take the freshly-allocated id
//! as an explicit argument rather than bumping an internal counter – the only
//! departure from upstream's `++internal->clause_id` inside `Proof`.

// The tracer API mirrors cadical's full `Tracer`/`Proof` surface verbatim; many
// methods/events are part of the public contract even before the solver emits
// them, so dead code here is expected.
use crate::prelude::*;

#[cfg(feature = "std")]
pub mod drat;
pub mod lrat;
pub mod tracer;

// Legacy generic-over-`W` text writers (kept for API back-compat; the solver
// uses the tracers above).
#[cfg(feature = "std")]
mod legacy;

#[cfg(feature = "std")]
pub(crate) use drat::DratTracer;
#[cfg(feature = "std")]
pub use legacy::LratWriter;
#[cfg(feature = "std")]
pub use lrat::LratTracer;
pub(crate) use lrat::MemoryLratTracer;
pub use lrat::{LratTranscript, LratTranscriptHandle};
pub use tracer::{ConclusionType, Tracer};

/// `x` as a LEB128 varint – seven bits to a byte, the high bit set on
/// every byte but the last – the format of every id and literal in a DRAT
/// binary and an LRAT line.
#[cfg(feature = "std")]
pub(crate) fn write_varint(writer: &mut impl std::io::Write, mut x: u64) {
    while x & !0x7f != 0 {
        let _ = writer.write_all(&[((x & 0x7f) | 0x80) as u8]);
        x >>= 7;
    }
    let _ = writer.write_all(&[x as u8]);
}

/// The proof manager (`class Proof`).
///
/// Holds the list of attached [`Tracer`]s plus per-call scratch buffers
/// (`clause`, `proof_chain`, `clause_id`, `redundant`, `witness`) that mirror
/// upstream's private state. Each public method stages a single event into the
/// scratch and fans it out.
pub struct Proof {
    tracers: Vec<Box<dyn Tracer + Send + Sync>>,
    // Scratch buffers mirroring upstream's `clause` / `proof_chain`.
    clause: Vec<i32>,
    proof_chain: Vec<i64>,
    clause_id: i64,
    redundant: bool,
    witness: i32,
    /// Debug builds: the clause set a checker holds, as the lines so far
    /// leave it – how many times each literal set is on record.  A DRAT
    /// checker knows a clause only by the line that added it, so under that
    /// tracer the search asserts that every clause it propagates with is on
    /// record here (#226: three passes added clauses with no line, and
    /// vivification rewrote them in place).
    #[cfg(debug_assertions)]
    shadow: FxHashMap<Vec<i32>, usize>,
}

impl Proof {
    /// `Proof::Proof`.
    pub fn new() -> Self {
        Self {
            tracers: Vec::new(),
            clause: Vec::new(),
            proof_chain: Vec::new(),
            clause_id: 0,
            redundant: false,
            witness: 0,
            #[cfg(debug_assertions)]
            shadow: FxHashMap::default(),
        }
    }

    /// Debug builds: is the clause `c` one a checker holds, by the lines so
    /// far?  `false` for a clause never announced, or announced and since
    /// deleted.
    #[cfg(debug_assertions)]
    pub(crate) fn debug_holds(&self, c: &[i32]) -> bool {
        let mut key = c.to_vec();
        key.sort_unstable();
        self.shadow.get(&key).is_some_and(|&n| n > 0)
    }

    #[cfg(debug_assertions)]
    fn shadow_add(&mut self, clause: &[i32]) {
        let mut key = clause.to_vec();
        key.sort_unstable();
        *self.shadow.entry(key).or_insert(0) += 1;
    }

    #[cfg(debug_assertions)]
    fn shadow_remove(&mut self, clause: &[i32]) {
        let mut key = clause.to_vec();
        key.sort_unstable();
        if let Some(n) = self.shadow.get_mut(&key) {
            *n = n.saturating_sub(1);
        }
    }

    /// Number of attached tracers.
    #[must_use]
    pub fn empty(&self) -> bool {
        self.tracers.is_empty()
    }

    /// `Proof::connect` – attach a tracer.
    pub fn connect(&mut self, tracer: Box<dyn Tracer + Send + Sync>) {
        self.tracers.push(tracer);
    }

    // ======== original clauses ========

    /// `add_original_clause(id, redundant, clause)`.
    pub(crate) fn add_original_clause(&mut self, id: i64, redundant: bool, c: &[i32]) {
        self.clause.clear();
        self.clause.extend_from_slice(c);
        self.clause_id = id;
        self.redundant = redundant;
        self.fan_add_original_clause(false);
    }

    // ======== derived clauses ========

    /// `add_derived_empty_clause(id, chain)`.
    pub(crate) fn add_derived_empty_clause(&mut self, id: i64, chain: &[i64]) {
        self.clause.clear();
        self.proof_chain.clear();
        self.proof_chain.extend_from_slice(chain);
        self.clause_id = id;
        self.redundant = false;
        self.fan_add_derived_clause();
    }

    /// `add_derived_unit_clause(id, unit, chain)`.
    pub(crate) fn add_derived_unit_clause(&mut self, id: i64, unit: i32, chain: &[i64]) {
        self.clause.clear();
        self.clause.push(unit);
        self.proof_chain.clear();
        self.proof_chain.extend_from_slice(chain);
        self.clause_id = id;
        self.redundant = false;
        self.fan_add_derived_clause();
    }

    /// `add_derived_clause(id, redundant, clause, chain)`.
    pub(crate) fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        c: &[i32],
        chain: &[i64],
    ) {
        self.clause.clear();
        self.clause.extend_from_slice(c);
        self.proof_chain.clear();
        self.proof_chain.extend_from_slice(chain);
        self.clause_id = id;
        self.redundant = redundant;
        self.fan_add_derived_clause();
    }

    // ======== deletion / weakening ========

    /// `delete_clause(id, redundant, clause)`.
    pub fn delete_clause(&mut self, id: i64, redundant: bool, c: &[i32]) {
        self.clause.clear();
        self.clause.extend_from_slice(c);
        self.clause_id = id;
        self.redundant = redundant;
        self.fan_delete_clause();
    }

    // ======== finalization ========

    // ======== in-place clause rewriting (flush / strengthen) ========

    /// `strengthen_clause` – record a clause with one literal removed.
    /// `new_id` is the freshly-allocated id; `kept` the remaining literals;
    /// `chain` the LRAT hints.
    pub fn strengthen_clause(&mut self, new_id: i64, redundant: bool, kept: &[i32], chain: &[i64]) {
        self.clause.clear();
        self.clause.extend_from_slice(kept);
        self.proof_chain.clear();
        self.proof_chain.extend_from_slice(chain);
        self.clause_id = new_id;
        self.redundant = redundant;
        self.fan_add_derived_clause();
    }

    /// `strengthen(id)`.
    pub fn strengthen(&mut self, id: i64) {
        self.clause_id = id;
        for t in self.tracers.iter_mut() {
            t.strengthen(self.clause_id);
        }
        self.clause_id = 0;
    }

    // ======== incremental / status / conclusions ========

    /// `add_assumption(lit)`.
    pub fn add_assumption(&mut self, lit: i32) {
        for t in self.tracers.iter_mut() {
            t.add_assumption(lit);
        }
    }

    /// `add_constraint(clause)`.
    pub fn add_constraint(&mut self, c: &[i32]) {
        for t in self.tracers.iter_mut() {
            t.add_constraint(c);
        }
    }

    /// `report_status(status, id)`.
    #[cfg(test)]
    pub(crate) fn report_status(&mut self, status: i32, id: i64) {
        for t in self.tracers.iter_mut() {
            t.report_status(status, id);
        }
    }

    /// `begin_proof(id)`.
    pub(crate) fn begin_proof(&mut self, id: i64) {
        for t in self.tracers.iter_mut() {
            t.begin_proof(id);
        }
    }

    /// `flush` – flush every attached file tracer.
    pub fn flush(&mut self, print: bool) {
        for t in self.tracers.iter_mut() {
            t.flush(print);
        }
    }

    /// `close` – close every attached file tracer.
    pub fn close(&mut self, print: bool) {
        for t in self.tracers.iter_mut() {
            t.close(print);
        }
    }

    // ======== private fan-outs (mirror upstream's private dispatchers) ========

    fn fan_add_original_clause(&mut self, restore: bool) {
        let (id, redundant) = (self.clause_id, self.redundant);
        let clause = core::mem::take(&mut self.clause);
        #[cfg(debug_assertions)]
        self.shadow_add(&clause);
        for t in self.tracers.iter_mut() {
            t.add_original_clause(id, redundant, &clause, restore);
        }
        self.clause_id = 0;
    }

    fn fan_add_derived_clause(&mut self) {
        let (id, redundant, witness) = (self.clause_id, self.redundant, self.witness);
        let clause = core::mem::take(&mut self.clause);
        let chain = core::mem::take(&mut self.proof_chain);
        #[cfg(debug_assertions)]
        self.shadow_add(&clause);
        for t in self.tracers.iter_mut() {
            t.add_derived_clause(id, redundant, witness, &clause, &chain);
        }
        self.clause_id = 0;
        self.witness = 0;
    }

    fn fan_delete_clause(&mut self) {
        let (id, redundant) = (self.clause_id, self.redundant);
        let clause = core::mem::take(&mut self.clause);
        #[cfg(debug_assertions)]
        self.shadow_remove(&clause);
        for t in self.tracers.iter_mut() {
            t.delete_clause(id, redundant, &clause);
        }
        self.clause_id = 0;
    }

    // ======== helpers used by the solver to gather a clause's external form ========
}

impl Default for Proof {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for Proof {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Proof")
            .field("tracers", &self.tracers.len())
            .field("clause_id", &self.clause_id)
            .finish()
    }
}

#[cfg(test)]
mod tests;
