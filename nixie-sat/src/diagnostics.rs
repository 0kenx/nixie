//! The SAT core's diagnostics, declared once (ADR 0028): the dumps, the
//! counter a study arms and the content traces. A diagnostic is the user's
//! and the subscriber's, never a solver's, so the table is read once into a
//! process-wide memo ([`diag`]); a trace that only gates a `tracing` event
//! is a target instead, and reads nothing here.

use crate::prelude::OnceLock;
use nixie_base::knob_table;
use nixie_base::knobs::{self, Value};

knob_table! {
    /// The SAT core's diagnostics: a dump's path, a counter's arm, a
    /// content trace's key.
    pub(crate) struct SatDiagnostics {
        /// `NIXIE_DUMP_CNF=<path>`: the CNF as the search first sees it.
        pub dump_cnf: Value<'static> = "NIXIE_DUMP_CNF", None, knobs::text;
        /// `NIXIE_DUMP_CNF_AT_SAT=<path>`: the CNF when a model is found.
        pub dump_cnf_at_sat: Value<'static> = "NIXIE_DUMP_CNF_AT_SAT", None, knobs::text;
        /// `NIXIE_CLAUSE_AT=<id>`: one clause's literals at a reduce.
        pub clause_at: Option<u64> = "NIXIE_CLAUSE_AT", None, knobs::opt_parse;
        /// `NIXIE_WDUMP_RANGE=<lo>-<hi>`: the watch lists dumped on every
        /// second conflict in the range.
        pub wdump_range: Value<'static> = "NIXIE_WDUMP_RANGE", None, knobs::text;
        /// `NIXIE_DB_DUMP_AT=<conflicts>`: the clause database at a conflict.
        pub db_dump_at: Option<u64> = "NIXIE_DB_DUMP_AT", None, knobs::opt_parse;
        /// `NIXIE_DUMP_GATE_CLASSES=<path>`: the gate congruence classes.
        pub dump_gate_classes: Value<'static> = "NIXIE_DUMP_GATE_CLASSES", None, knobs::text;
        /// `NIXIE_GATE_CLOSURE_PROOF_MARK=<path>`: with a DRAT tracer writing
        /// `<path>` and `nixie_sat::solver::congruence` traced at `debug`, an
        /// event with the byte at which the closure's part of the proof ends
        /// (a checker run on the file up to it verifies exactly its lemmas).
        pub gate_closure_proof_mark: Value<'static> = "NIXIE_GATE_CLOSURE_PROOF_MARK", None, knobs::text;
        /// `NIXIE_DUMP_ELIM_ENTRY=<path>`: the clause database entering an
        /// elimination phase.
        pub dump_elim_entry: Value<'static> = "NIXIE_DUMP_ELIM_ENTRY", None, knobs::text;
        /// `NIXIE_DUMP_ELIM_PHASE=<spec>`: a phase's elimination state.
        pub dump_elim_phase: Value<'static> = "NIXIE_DUMP_ELIM_PHASE", None, knobs::text;
        /// `NIXIE_DUMP_BIG=<path>`, `NIXIE_DUMP_WATCHES=<path>`: the binary
        /// implication graph and the watch lists before a rebuild, and
        /// `NIXIE_DUMP_WATCHES_POST`, `NIXIE_DUMP_BIG_POST` after it.
        pub dump_big: Value<'static> = "NIXIE_DUMP_BIG", None, knobs::text;
        /// See [`Self::dump_big`].
        pub dump_watches: Value<'static> = "NIXIE_DUMP_WATCHES", None, knobs::text;
        /// See [`Self::dump_big`].
        pub dump_watches_post: Value<'static> = "NIXIE_DUMP_WATCHES_POST", None, knobs::text;
        /// See [`Self::dump_big`].
        pub dump_big_post: Value<'static> = "NIXIE_DUMP_BIG_POST", None, knobs::text;
        /// `NIXIE_DUMP_POSTSSR=<path>`: the CNF after the pre-search SSR.
        pub dump_postssr: Value<'static> = "NIXIE_DUMP_POSTSSR", None, knobs::text;
        /// `NIXIE_CSR_SHADOW=1`: the CSR mirror is maintained and compared
        /// against the `Vec` lists at every rebuild (a diagnostic).
        pub csr_shadow: bool = "NIXIE_CSR_SHADOW", false, knobs::on_if_one_or_true;
        /// `NIXIE_CSR_CONTENT_TRACE=<code>`: every mutation of one watch list.
        pub csr_content_trace: Value<'static> = "NIXIE_CSR_CONTENT_TRACE", None, knobs::text;
        /// `NIXIE_CSR_MUT_TRACE=<code>`: one watch list's mutations, or
        /// `all` for every list's.
        pub csr_mut_trace: Option<usize> = "NIXIE_CSR_MUT_TRACE", None, knobs::opt_parse;
        /// See [`Self::csr_mut_trace`].
        pub csr_mut_trace_all: bool = "NIXIE_CSR_MUT_TRACE", false,
            |v: Value<'_>| v.map(|v| v == "all");
        /// `NIXIE_CWRITE=<clause>`: the clause writes of one clause.
        pub cwrite: Option<usize> = "NIXIE_CWRITE", None, knobs::opt_parse;
        /// `NIXIE_BT_WHERE=<n>`: a backtrace at the n-th backtrack.
        pub bt_where: Option<u64> = "NIXIE_BT_WHERE", None, knobs::opt_parse;
        /// `NIXIE_DB_DIGEST=<step>`: a periodic clause-database digest.
        pub db_digest_step: Option<u64> = "NIXIE_DB_DIGEST", None, knobs::opt_parse;
        /// `NIXIE_BCP_STATS=1`: arms the per-event BCP anatomy counters.
        pub bcp_stats: bool = "NIXIE_BCP_STATS", false, knobs::on_if_nonzero;
        /// `NIXIE_VMTF_SCAN=1`: arms the VMTF scan-length counter.
        pub vmtf_scan: bool = "NIXIE_VMTF_SCAN", false, knobs::on_if_nonzero;
        /// `NIXIE_REASON_STATS=1`: arms the reason-split BCP counters.
        pub reason_stats: bool = "NIXIE_REASON_STATS", false, knobs::on_if_nonzero;
        /// `NIXIE_CHECK_FIXPOINT`: re-check the assignment fixpoint at
        /// decision points (a debug build's probe).
        pub check_fixpoint: bool = "NIXIE_CHECK_FIXPOINT", false, knobs::on_if_set;
        /// `NIXIE_CLAUSE_TRAFFIC_PARITY=1`: the instrumented clause-traffic
        /// parity run (`clause-traffic` feature).
        pub clause_traffic_parity: bool = "NIXIE_CLAUSE_TRAFFIC_PARITY", false,
            |v: Value<'_>| v.map(|v| v == "1");
        /// `NIXIE_REGION_PARITY=1`: the instrumented BCP-region parity run
        /// (`bcp-regions` feature).
        pub region_parity: bool = "NIXIE_REGION_PARITY", false, |v: Value<'_>| v.map(|v| v == "1");
    }
}

/// The process's diagnostics, read once: a diagnostic switch is the user's
/// and the subscriber's, so one reading serves every solver.
pub(crate) fn diag() -> &'static SatDiagnostics {
    static DIAG: OnceLock<SatDiagnostics> = OnceLock::new();
    DIAG.get_or_init(SatDiagnostics::from_env)
}
