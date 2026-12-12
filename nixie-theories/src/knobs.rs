//! The theories' experiment switches, declared once (ADR 0028): the table
//! macro and its rules are `nixie_base::knobs`, reached through `nixie_core`.
//!
//! Every `NIXIE_*` variable a theory reads to change what it does is a row
//! of [`Knobs`]. A theory solver holds its knobs as a field, filled from its
//! configuration at construction
//! (`arithmetic::ArithSolver::{mixed_with_knobs, lia_with_knobs}`,
//! `config::BvConfig::knobs`, `graph::GraphModel::with_knobs`) and read where it is
//! used; a free function that reduces terms outside a solver takes the
//! caller's knobs as a parameter. The orchestrator carries the table in its
//! own configuration and hands it to every theory it builds, so two
//! solvers in one process differ in any switch with no environment change;
//! a theory built alone takes the typed default.

use nixie_core::knob_table;
use nixie_core::knobs::{self, Value};

/// How the arithmetic solver memoizes an inequality atom's slack row
/// (`NIXIE_ATOM_SLACK_MEMO`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum AtomSlackMemo {
    /// No memo.
    Off,
    /// Non-strict inequalities only.
    NonStrict,
    /// Strict inequalities only.
    Strict,
    /// Every inequality.
    #[default]
    All,
}

/// Which atom the graph propagator proposes at a decision
/// (`NIXIE_GRAPH_DECIDE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum GraphDecide {
    /// No proposal.
    #[default]
    None,
    /// The first undecided atom, proposing `true`.
    FirstTrue,
    /// The last undecided atom, proposing `true` (the matched null).
    LastTrue,
    /// The first undecided atom, proposing `false`.
    FirstFalse,
    /// The last undecided atom, proposing `false`.
    LastFalse,
}

/// How the nonlinear search's CDCL stage is armed (`NIXIE_NIA_CDCL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum NiaCdcl {
    /// Off (the default: the verified-safe stages only).
    #[default]
    Off,
    /// Armed for any set value but `0`.
    On,
}

knob_table! {
    /// The theories' experiment switches: one row per variable, the typed
    /// default, and the rule an unset variable leaves it at.
    pub struct Knobs {
        // ======== arithmetic ========
        /// The general narrow direction-2 derivation in the bounds pass
        /// (`NIXIE_S6_NDIR2=1`).
        pub s6_ndir2: bool = "NIXIE_S6_NDIR2", false, knobs::on_if_one;
        /// The pinned-basic direction-2 derivation in the bounds pass: on;
        /// `NIXIE_S6_PINNED=0` opts out.
        pub s6_pinned: bool = "NIXIE_S6_PINNED", true, knobs::on_unless_zero;
        /// Sum-of-infeasibility pivoting in the simplex (`NIXIE_ARITH_SOI=1`);
        /// beside the typed `SimplexConfig::enable_soi`.
        pub arith_soi: bool = "NIXIE_ARITH_SOI", false, knobs::on_if_one;
        /// Re-verify each delta bound after a pivot (`NIXIE_DELTA_VERIFY=1`).
        pub delta_verify: bool = "NIXIE_DELTA_VERIFY", false, knobs::on_if_one;
        /// Row propagation of bound conflicts (`NIXIE_ROWPROP=1`).
        pub rowprop: bool = "NIXIE_ROWPROP", false, knobs::on_if_one;
        /// The CDCL-visible LIA branch channel: on since the rung-3
        /// campaign; `NIXIE_LIA_BRANCH_LEMMA=0` restores the unarmed search.
        pub lia_branch_lemma: bool = "NIXIE_LIA_BRANCH_LEMMA", true, knobs::on_unless_zero;
        /// How an inequality atom's slack row is memoized.
        pub atom_slack_memo: AtomSlackMemo = "NIXIE_ATOM_SLACK_MEMO", AtomSlackMemo::All,
            |v: Value<'_>| match v {
                Some("0") | Some("off") | Some("false") => Some(AtomSlackMemo::Off),
                Some("nonstrict") => Some(AtomSlackMemo::NonStrict),
                Some("strict") => Some(AtomSlackMemo::Strict),
                _ => Some(AtomSlackMemo::All),
            };

        // ======== bit-vectors ========
        /// `bvmul` encodes as the row-array multiplier (`NIXIE_BV_MUL_ARRAY=1`);
        /// off: the carry-save tree is the landed default.
        pub bv_mul_array: bool = "NIXIE_BV_MUL_ARRAY", false, knobs::on_if_nonzero;
        /// Blast-time gate structural hashing: on; `NIXIE_BV_GATE_SH=0` opts out.
        pub bv_gate_sh: bool = "NIXIE_BV_GATE_SH", true, knobs::on_unless_zero;
        /// The IR mode of the blast (`NIXIE_BV_IR=1`): off.
        pub bv_ir: bool = "NIXIE_BV_IR", false, knobs::on_if_one;
        /// Constant-flow simplification in the blast (`NIXIE_BV_CONST_FLOW=1`).
        pub bv_const_flow: bool = "NIXIE_BV_CONST_FLOW", false, knobs::on_if_one;
        /// The order encoding replaces pairwise for large `distinct`: on;
        /// `NIXIE_BV_DISTINCT_ORDER=0` or empty disables.
        pub bv_distinct_order: bool = "NIXIE_BV_DISTINCT_ORDER", true, knobs::on_unless_zero_or_empty;

        // ======== sets and bags ========
        /// Skip the bag equality-cardinality axioms (`NIXIE_NO_BAG_EQCARD`).
        pub no_bag_eqcard: bool = "NIXIE_NO_BAG_EQCARD", false, knobs::on_if_set;
        /// Skip the bag cardinality bounds (`NIXIE_NO_BAG_BOUNDS`).
        pub no_bag_bounds: bool = "NIXIE_NO_BAG_BOUNDS", false, knobs::on_if_set;

        // ======== graphs ========
        /// Which atom the graph propagator proposes at a decision
        /// (`NIXIE_GRAPH_DECIDE=1..4`; unset: none).
        pub graph_decide: GraphDecide = "NIXIE_GRAPH_DECIDE", GraphDecide::None,
            |v: Value<'_>| Some(match v {
                Some("1") => GraphDecide::FirstTrue,
                Some("2") => GraphDecide::LastTrue,
                Some("3") => GraphDecide::FirstFalse,
                Some("4") => GraphDecide::LastFalse,
                _ => GraphDecide::None,
            });

        // ======== nonlinear arithmetic ========
        /// The CDCL stage of the nonlinear search (`NIXIE_NIA_CDCL`): any set
        /// value but `0` arms it; off, the verified-safe stages only.
        pub nia_cdcl: NiaCdcl = "NIXIE_NIA_CDCL", NiaCdcl::Off,
            |v: Value<'_>| Some(match v {
                Some(v) if v != "0" => NiaCdcl::On,
                _ => NiaCdcl::Off,
            });
        /// The CNF dispatch for any goal size (`NIXIE_NIA_CNF`); unset: only
        /// under the size ceiling.
        pub nia_cnf: bool = "NIXIE_NIA_CNF", false, knobs::on_if_set;
        /// The CDCL stage's deadline, in milliseconds (at least 100).
        pub nia_cdcl_ms: Option<u64> = "NIXIE_NIA_CDCL_MS", None, knobs::opt_parse;
        /// The CDCL stage's conflict budget.
        pub nia_cdcl_conflicts: Option<u64> = "NIXIE_NIA_CDCL_CONFLICTS", None, knobs::opt_parse;
    }
}

impl Knobs {
    /// The bit-vector order encoding of `distinct`: the same switch the
    /// orchestrator's unified path reads, so a goal's two spellings of a
    /// large `distinct` agree.
    #[must_use]
    pub fn bv_distinct_order(&self) -> bool {
        self.bv_distinct_order
    }
}
