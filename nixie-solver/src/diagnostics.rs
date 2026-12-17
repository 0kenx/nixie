//! The orchestrator's diagnostics, declared once (ADR 0028): the dumps and
//! the counters a study arms. A diagnostic is the user's and the
//! subscriber's, never a solver's, so the table is read once into a
//! process-wide memo ([`diag`]); a trace that only gates a `tracing` event
//! is a target instead, and reads nothing here.

use crate::prelude::OnceLock;
use nixie_core::knob_table;
use nixie_core::knobs::{self, Value};

knob_table! {
    /// The orchestrator's diagnostics: a dump's path, a counter's arm, a
    /// dump's cap.
    pub(crate) struct SolverDiagnostics {
        /// `NIXIE_DUMP_TERMS=<path>`: the encoded terms before a check.
        pub dump_terms: Value<'static> = "NIXIE_DUMP_TERMS", None, knobs::text;
        /// `NIXIE_DUMP_CNF=<path>`: the pure-BV dispatch's CNF (the SAT
        /// core's dump variable, read here for the dispatched solve).
        pub dump_cnf: Value<'static> = "NIXIE_DUMP_CNF", None, knobs::text;
        /// `NIXIE_BV_DUMP_PRE=<path>`: the bit-vector terms before the
        /// preprocessor runs.
        pub bv_dump_pre: Value<'static> = "NIXIE_BV_DUMP_PRE", None, knobs::text;
        /// `NIXIE_BV_DUMP_ASK=<path>`: each assertion the bit-vector ask
        /// decides at assert time, in SMT2 with its declarations, as
        /// `<path>.<n>.smt2` under a `; decided true|false` first line.
        pub bv_dump_ask: Value<'static> = "NIXIE_BV_DUMP_ASK", None, knobs::text;
        /// `NIXIE_CERT_DUMP=<dir>`: the certified mode's artefacts.
        pub cert_dump: Value<'static> = "NIXIE_CERT_DUMP", None, knobs::text;
        /// `NIXIE_NET_DUMP_CLAUSES`: dump a failed network's clauses.
        pub net_dump_clauses: bool = "NIXIE_NET_DUMP_CLAUSES", false, knobs::on_if_set;
        /// `NIXIE_THEORY_CONFLICT_DUMP=<n>`: every theory conflict's
        /// antecedents, up to `n` clauses.
        pub theory_conflict_dump_limit: Option<u32> = "NIXIE_THEORY_CONFLICT_DUMP", None, knobs::opt_parse;
        /// `NIXIE_APROP_ROW_DUMP_N=<n>`: the clauses a derived propagation's
        /// verification covers.
        pub aprop_row_dump_n: u32 = "NIXIE_APROP_ROW_DUMP_N", 500, knobs::parse;
        /// `NIXIE_APROP_CENSUS`: arm the arithmetic conflict census.
        pub aprop_census: bool = "NIXIE_APROP_CENSUS", false, knobs::on_if_set;
        /// `NIXIE_AUDIT_NLZBS`: run the nlzbs audit against the corpus.
        pub audit_nlzbs: bool = "NIXIE_AUDIT_NLZBS", false, knobs::on_if_set;
    }
}

/// The process's diagnostics, read once: a diagnostic switch is the user's
/// and the subscriber's, so one reading serves every solver.
pub(crate) fn diag() -> &'static SolverDiagnostics {
    static DIAG: OnceLock<SolverDiagnostics> = OnceLock::new();
    DIAG.get_or_init(SolverDiagnostics::from_env)
}
