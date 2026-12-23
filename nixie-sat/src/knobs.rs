//! The SAT core's experiment switches, declared once (ADR 0028).
//!
//! Every `NIXIE_*` variable the core reads to change what it does is a row
//! of [`SatKnobs`], and the table is carried by
//! [`crate::SolverConfig::knobs`]: a `Solver` reads its switches there, so
//! two solvers in one process differ in any of them with no environment
//! change, and `nixie_sat::SolverConfig::with_env_overrides` is the front
//! end's form – the typed defaults with the process's overrides. The
//! diagnostics (a trace, a dump, a counter a study arms) are
//! the crate's `diagnostics` table, process-wide by nature.
//!
//! A row names its rule. The eight truthiness conventions the read sites
//! grew are the functions of `nixie_base::knobs`; an unset variable leaves
//! the row's default in every configuration, `no_std` included.  Every
//! field's type is public, so a configuration in another crate changes one
//! switch by literal:
//!
//! ```
//! let knobs = nixie_sat::SatKnobs { rng_seed: Some(7), ..nixie_sat::SatKnobs::default() };
//! assert_eq!(knobs.rng_seed, Some(7));
//! ```

use nixie_base::knob_table;
use nixie_base::knobs::{self, F64Knob, Value};

#[cfg(test)]
mod tests;

/// cadical `probeeffort` (per-mille of search ticks as the probe budget):
/// the default of [`SatKnobs::probe_permille`].
pub(crate) const PROBE_EFFORT_PERMILLE: u64 = 80;

/// The subsumption schedule a dirty-set round runs (`NIXIE_SUBSUME2`):
/// the mode the variable names, else by the arms that imply it.
///
/// * `Full` – full scan every round (the legacy schedule): every live
///   clause scheduled, every literal scanned, every checked clause connected.
/// * `Recency` – cadical's dirty-literal schedule: clauses with >= 2 literals
///   marked since the last round, the literals scheduled.
/// * `RandomSlice` – **randomized partial subsumption (the default since
///   2026-09-07)**: identical machinery, but the flagged set is a fresh
///   random slice of the literal space each round (same size as the
///   natural marking rate).  Measured on the 54-file corpus x 5 seeds
///   (`agent/memory/studies/2026-09-07-inproc-effort-schedule.md`): conflicts
///   geomean **0.908x vs full** and wall **0.910x** (the recency arm
///   measured 1.08x – T/N 1.153, the recency semantic is negative at our
///   round cadence), P(solve) 179 vs 176, 0 verdict mismatches over 1060
///   cells.  Mechanism: rotating partial hygiene – coverage cycles
///   through the whole database without re-checking known-clean pairs
///   (full scan's waste) and without recency's systematic blind spots.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum SubsumeSchedule {
    /// The legacy full scan.
    Full,
    /// Schedule the clauses touched since the last round.
    Recency,
    /// A fresh random slice of the literal space each round.
    #[default]
    RandomSlice,
}

/// Where a factoring pass enqueues its fresh hub variable
/// (`NIXIE_FACTOR_SCHED`).  Public because a field of the public
/// [`SatKnobs`] holds it: a table with a field of a private type cannot be
/// built by literal outside its crate, and a configuration changes one
/// switch exactly so –
/// `SatKnobs { rng_seed: Some(7), ..SatKnobs::default() }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FreshSchedule {
    /// Bumped to the tail: the next decisions (the measured best arm here).
    #[default]
    Front,
    /// kissat's default: the oldest end of VMTF, decided last.
    Back,
    /// No adjustment.
    Leave,
}

knob_table! {
    /// The SAT core's experiment switches: one row per variable, the typed
    /// default, and the rule an unset variable leaves it at.
    pub struct SatKnobs {
        // ======== sweep and pre-search ========
        /// The kitten SAT sweep (`NIXIE_SWEEP=0` opts out): on since the
        /// 2026-09-08 characterization (+35 solved at cap, 0 verdict
        /// disagreements, conflicts 0.949×).
        pub kitten_sweep: bool = "NIXIE_SWEEP", true, knobs::on_unless_zero;
        /// Randomized sweep frontier expansion (kissat `sweeprand`).
        pub kitten_sweep_rand: bool = "NIXIE_SWEEP_RAND", false, knobs::on_if_nonzero;
        /// Matched null for the sweep's candidate ranking (the ranking
        /// scrambled by a hash of the variable index).
        pub kitten_sweep_null: bool = "NIXIE_SWEEP_NULL", false, knobs::on_if_nonzero;
        /// The sweep round's effort, in per-mille of the round window: 400
        /// matches kissat's absolute price where the sweep finds content.
        pub kitten_sweep_effort: u64 = "NIXIE_SWEEP_EFFORT", 400,
            |v: Value<'_>| knobs::parse_trim::<u64>(v).map(|n| n.min(10_000));
        /// Kitten-based definition extraction (kissat `definitions`): off
        /// until the arm clears the benchmarking discipline.
        pub definitions: bool = "NIXIE_DEFINITIONS", false, knobs::on_if_nonzero;
        /// The root sweep's retire half (cadical `collect.cpp`): on;
        /// `NIXIE_ROOT_SWEEP=0` restores the pre-sweep behaviour.
        pub root_sweep: bool = "NIXIE_ROOT_SWEEP", true, knobs::on_unless_zero;
        /// The root sweep's strip half: off – it answered a wrong `unsat`
        /// on two SAT corpus files.
        pub root_sweep_strip: bool = "NIXIE_ROOT_SWEEP_STRIP", false, knobs::on_if_nonzero;
        /// Pre-search structured BVA (`NIXIE_SBVA=1`), and its matched null.
        pub sbva: bool = "NIXIE_SBVA", false, knobs::on_if_one;
        /// Matched null for [`Self::sbva`].
        pub sbva_null: bool = "NIXIE_SBVA_NULL", false, knobs::on_if_set;
        /// Pre-search XOR reasoning (`NIXIE_XOR=1`), with its probe and
        /// search arms.
        pub xor: bool = "NIXIE_XOR", false, knobs::on_if_one;
        /// The XOR detector's probing arm (`NIXIE_XORPROBE`).
        pub xorprobe: bool = "NIXIE_XORPROBE", false, knobs::on_if_set;
        /// The XOR detector's search arm (`NIXIE_XORSEARCH`).
        pub xorsearch: bool = "NIXIE_XORSEARCH", false, knobs::on_if_set;
        /// Force one ELS round mid-search (`NIXIE_ELS_FORCE=1`), under the
        /// landed schedule.
        pub els_force: bool = "NIXIE_ELS_FORCE", false, knobs::on_if_one_or_true;
        /// The pre-search ELS round (kissat preprocess order): on since the
        /// 2026-09-21 par-2 flip; `NIXIE_ELS_PRESEARCH=0` opts out.
        pub els_presearch: bool = "NIXIE_ELS_PRESEARCH", true, knobs::on_unless_zero_or_false;
        /// The ternary×binary self-subsuming-resolution cascade in ELS
        /// rounds: on since the same flip; `NIXIE_SSR_BIN=0` opts out.
        pub ssr_binaries: bool = "NIXIE_SSR_BIN", true, knobs::on_unless_zero_or_false;
        /// The gate-congruence closure with rewriting in ELS rounds (AND,
        /// XOR, ITE gates; units and equivalences): on since #172;
        /// `NIXIE_GATE_CLOSURE=0` opts out.
        pub gate_closure: bool = "NIXIE_GATE_CLOSURE", true, knobs::on_unless_zero_or_false;
        /// Structural AND-gate recognition during elimination
        /// (`NIXIE_AND_GATES=1`, cadical `gates.cpp`).
        pub and_gates: bool = "NIXIE_AND_GATES", false, knobs::on_if_nonzero;
        /// The subsume fixpoint before elimination (`NIXIE_ELIM_SUBFIX=1`);
        /// bounded at 8 rounds.
        pub elim_subfix: bool = "NIXIE_ELIM_SUBFIX", false, knobs::on_if_nonzero;
        /// Eliminate one-sided (pure) variables inside BVE
        /// (`NIXIE_ELIM_ONESIDED=1`).
        pub elim_onesided: bool = "NIXIE_ELIM_ONESIDED", false, knobs::on_if_set;
        /// Reset the carried phase tables after a phase retires at least
        /// this many variables (a trajectory probe).
        pub elim_reset_phases: Option<u64> = "NIXIE_ELIM_RESET_PHASES", None, knobs::opt_parse;
        /// Gate subsumption: on since the 2026-09-21 par-2 flip;
        /// `NIXIE_GATE_SUBSUME=0` opts out.
        pub gate_subsume: bool = "NIXIE_GATE_SUBSUME", true, knobs::on_unless_zero_or_false;
        /// Gate subsumption's candidate-volume floor: below it the pass
        /// skips (its value tracks its retirement volume).
        pub gate_subsume_min: usize = "NIXIE_GATE_SUBSUME_MIN", 64, knobs::parse;
        /// BVE-after-fold skip policy (`NIXIE_FOLD_BVE_SKIP=1`): consume the
        /// phase-1 elimination when the pre-search fold retired enough.
        pub fold_bve_skip: bool = "NIXIE_FOLD_BVE_SKIP", false, knobs::on_if_one_or_true;
        /// The fold share (percent) that arms [`Self::fold_bve_skip`].
        pub fold_bve_skip_pct: u64 = "NIXIE_FOLD_BVE_SKIP_PCT", 25,
            |v: Value<'_>| knobs::parse::<u64>(v).map(|p| p.min(100));
        /// The pre-search backward simplification: `NIXIE_PRESUB=1` forces
        /// it past the auto-gate, `0` turns it off, unset leaves the gate
        /// (`formula_is_wide_uniform_cnf`); with its round count and its
        /// both-polarities probe.
        pub presub: Option<bool> = "NIXIE_PRESUB", None,
            |v: Value<'_>| Some(v.and_then(|v| {
                if v == "1" || v.eq_ignore_ascii_case("true") {
                    Some(true)
                } else if v == "0" || v.eq_ignore_ascii_case("false") {
                    Some(false)
                } else {
                    None
                }
            }));
        /// Rounds of pre-search backward simplification.
        pub presub_rounds: u32 = "NIXIE_PRESUB_ROUNDS", 1, |v: Value<'_>| knobs::parse::<u32>(v).filter(|n| *n >= 1);
        /// The z3-shaped both-polarities probe inside the pre-search pass.
        pub presub_z3probe: bool = "NIXIE_PRESUB_Z3PROBE", false, knobs::on_if_one_or_true;
        /// Chain factoring (`NIXIE_FACTOR=1`) beside the typed
        /// `SolverConfig::enable_factoring`.
        pub factor: bool = "NIXIE_FACTOR", false, knobs::on_if_one;
        /// Mid-search factoring rounds (`NIXIE_FACTOR_MID=1`): off – the
        /// factoring value measured entirely at pre-search.
        pub factor_mid: bool = "NIXIE_FACTOR_MID", false, knobs::on_if_one_or_true;
        /// A tick budget override for every factoring pass.
        pub factor_budget: Option<u64> = "NIXIE_FACTOR_BUDGET", None, knobs::opt_parse;
        /// Where a factoring pass enqueues its fresh hub variable.
        pub factor_sched: FreshSchedule = "NIXIE_FACTOR_SCHED", FreshSchedule::Front,
            |v: Value<'_>| match v {
                Some("back") => Some(FreshSchedule::Back),
                Some("leave") => Some(FreshSchedule::Leave),
                _ => Some(FreshSchedule::Front),
            };
        /// Mid-search AND-gate factoring's 2-chain shape (`NIXIE_ANDGATE=2`)
        /// against per-tail hubs, with the round's top-K pivots, introduction
        /// cap and per-pair tail cap.
        pub andgate_pair: bool = "NIXIE_ANDGATE", false, |v: Value<'_>| v.map(|v| v == "2");
        /// The pivots ranked per mid-search AND-gate round.
        pub andgate_top: usize = "NIXIE_ANDGATE_TOP", 256, knobs::parse;
        /// The round's introduction cap override.
        pub andgate_max_intros: Option<usize> = "NIXIE_ANDGATE_MAXI", None, knobs::opt_parse;
        /// The tails kept per pivot pair (at least 3; unset: all).
        pub andgate_max_tails: Option<usize> = "NIXIE_ANDGATE_MAXT", None,
            |v: Value<'_>| Some(knobs::parse::<usize>(v).filter(|k| *k >= 3));

        // ======== analysis and learning ========
        /// Block-UIP clause shrinking's matched null (`NIXIE_SHRINK_NULL=1`).
        pub shrink_null: bool = "NIXIE_SHRINK_NULL", false, knobs::on_if_nonzero;
        /// Mode-gated bumping (`NIXIE_BUMP_MODE_GATE=1`: a conflict bumps the
        /// active mode's decision structure only) and its matched null.
        pub bump_mode_gate: bool = "NIXIE_BUMP_MODE_GATE", false, knobs::on_if_nonzero;
        /// Matched null for [`Self::bump_mode_gate`].
        pub bump_mode_gate_null: bool = "NIXIE_BUMP_MODE_GATE_NULL", false, knobs::on_if_nonzero;
        /// On-the-fly strengthening at analysis time (cadical OTFS).
        pub otfs: bool = "NIXIE_OTFS", false, knobs::on_if_nonzero;
        /// Eager subsumption of recently learned clauses (cadical
        /// `eagerly_subsume_recently_learned_clauses`).
        pub eager_sub: bool = "NIXIE_EAGER_SUB", false, knobs::on_if_nonzero;
        /// On-the-fly vivify subsumption off (`NIXIE_VIVIFY_OTF=0`).
        pub vivify_otf_disabled: bool = "NIXIE_VIVIFY_OTF", false, knobs::on_if_zero;
        /// Keep learned clauses out of original-slot promotion.
        pub nopromote: bool = "NIXIE_NOPROMOTE", false, knobs::on_if_set;
        /// The restart EMAs take the previous conflict's walk glue (a
        /// matched null), or the stored clause's LBD (the pre-port input).
        pub glue_null: bool = "NIXIE_GLUE_NULL", false, knobs::on_if_nonzero;
        /// The pre-port input of the restart EMAs (an attribution arm).
        pub glue_legacy: bool = "NIXIE_GLUE_LEGACY", false, knobs::on_if_nonzero;
        /// Chronological trail reuse's matched null: a scrambled bump key.
        pub chrono_reuse_null: bool = "NIXIE_CHRONOREUSE_NULL", false, knobs::on_if_nonzero;
        /// The probe-ranking experiment's matched null.
        pub probe_null: bool = "NIXIE_PROBE_NULL", false, knobs::on_if_nonzero;
        /// The walk-warmup study's matched null (every phase bit inverted).
        pub warmup_null: bool = "NIXIE_WARMUP_NULL", false, knobs::on_if_nonzero;
        /// The walk objective strips fixed-false literals (a study arm whose
        /// multi-seed verdict was chaos-shaped).
        pub walk_strip_fixed: bool = "NIXIE_WALK_STRIP_FIXED", false, knobs::on_if_nonzero;
        /// A pre-search walk of this many flips (`NIXIE_PREWALK=<flips>`);
        /// seeding the saved phases from its local optimum.
        pub prewalk: Option<u64> = "NIXIE_PREWALK", None,
            |v: Value<'_>| Some(knobs::parse::<u64>(v).filter(|f| *f > 0));

        // ======== restarts and stabilization ========
        /// The cadical `stabilizing()` schedule port and its matched null
        /// (the same phase lengths in a shuffled order).
        pub stab_faithful: bool = "NIXIE_STAB_FAITHFUL", false, knobs::on_if_nonzero;
        /// Matched null for [`Self::stab_faithful`].
        pub stab_null: bool = "NIXIE_STAB_NULL", false, knobs::on_if_nonzero;
        /// The tiered per-mode schedule arm (`NIXIE_TIERED=1`) and its
        /// matched null (each phase's policy set drawn by a PRNG coin).
        pub tiered: bool = "NIXIE_TIERED", false, knobs::on_if_nonzero;
        /// Matched null for [`Self::tiered`].
        pub tiered_null: bool = "NIXIE_TIERED_NULL", false, knobs::on_if_nonzero;
        /// A focused-mode restart also fires when the gap exceeds this
        /// multiple of the recent restart-gap EMA (`NIXIE_RESTART_STALL=<k>`).
        pub restart_stall: Option<F64Knob> = "NIXIE_RESTART_STALL", None,
            |v: Value<'_>| Some(knobs::parse_trim::<f64>(v).filter(|k| *k > 0.0).map(F64Knob));
        /// The stall trigger's matched null (the gaps reordered).
        pub restart_stall_null: bool = "NIXIE_RESTART_STALL_NULL", false, knobs::on_if_nonzero;
        /// A focused-mode restart floor, in conflicts, armed only in a glue
        /// drought (`NIXIE_RESTART_DROUGHT_MAXGAP=<n>`).
        pub restart_drought_maxgap: Option<u64> = "NIXIE_RESTART_DROUGHT_MAXGAP", None,
            |v: Value<'_>| Some(knobs::parse_trim::<u64>(v).filter(|n| *n > 0));
        /// A focused-mode restart floor, in conflicts
        /// (`NIXIE_RESTART_MAXGAP=<n>`).
        pub restart_maxgap: Option<u64> = "NIXIE_RESTART_MAXGAP", None,
            |v: Value<'_>| Some(knobs::parse_trim::<u64>(v).filter(|n| *n > 0));
        /// The focused-margin study's matched null (`NIXIE_FOCUSED_MARGIN_NULL=1`);
        /// its pass-skip period, its dec/conf-adaptive ramp and its margin.
        pub focused_margin_null: bool = "NIXIE_FOCUSED_MARGIN_NULL", false, knobs::on_if_one;
        /// The null's pass-skip period.
        pub focused_fire_every: u64 = "NIXIE_FOCUSED_FIRE_EVERY", 20,
            |v: Value<'_>| knobs::parse::<u64>(v).filter(|k| *k >= 1);
        /// The dec/conf-adaptive margin arm (`NIXIE_FOCUSED_ADAPTIVE=1`).
        pub focused_adaptive: bool = "NIXIE_FOCUSED_ADAPTIVE", false, knobs::on_if_one;
        /// The focused Glucose restart margin.
        pub focused_margin: F64Knob = "NIXIE_FOCUSED_MARGIN", F64Knob(1.10),
            |v: Value<'_>| knobs::parse::<f64>(v).filter(|m| *m >= 1.0).map(F64Knob);

        // ======== reduction ========
        /// Shield recently used learned clauses from tier-percentage
        /// deletion: off – corpus-negative in screening.
        pub reduce_used_shield: bool = "NIXIE_REDUCE_USED_SHIELD", false, knobs::on_unless_zero;
        /// The kissat-shaped retention arm (usage-quantile tier bounds, a
        /// deletion fraction growing with the reduction count).
        pub kissat_reduce: bool = "NIXIE_KISSAT_REDUCE", false, knobs::on_if_nonzero;
        /// The cadical `reduce.cpp` port: schedule-driven reduction with
        /// glue/used-tiered retention.
        pub cadical_reduce: bool = "NIXIE_CADICAL_REDUCE", false, knobs::on_if_nonzero;
        /// Matched null for [`Self::cadical_reduce`] (a uniform draw).
        pub cadical_reduce_null: bool = "NIXIE_CADICAL_REDUCE_NULL", false, knobs::on_if_nonzero;
        /// Adaptive retention: rank by usage only when glue is uninformative.
        pub reduce_adapt: bool = "NIXIE_REDUCE_ADAPT", false, knobs::on_if_nonzero;
        /// Inverted matched null for [`Self::reduce_adapt`].
        pub reduce_adapt_null: bool = "NIXIE_REDUCE_ADAPT_NULL", false, knobs::on_if_nonzero;
        /// Rank reduce candidates least-used-first.
        pub reduce_by_used: bool = "NIXIE_REDUCE_BY_USED", false, knobs::on_if_nonzero;
        /// Clause-arena compaction: on; `NIXIE_NO_ARENA_COMPACT=1` disables.
        pub arena_compact: bool = "NIXIE_NO_ARENA_COMPACT", true,
            |v: Value<'_>| knobs::on_if_nonzero(v).map(|b| !b);
        /// The share of each tier a reduce deletes (percent): core, mid;
        /// local – the historical 10 / 30 / 75.
        pub reduce_pct_core: usize = "NIXIE_REDUCE_PCT_CORE", 10, |v: Value<'_>| knobs::parse::<usize>(v).filter(|p| *p <= 100);
        /// See [`Self::reduce_pct_core`].
        pub reduce_pct_mid: usize = "NIXIE_REDUCE_PCT_MID", 30, |v: Value<'_>| knobs::parse::<usize>(v).filter(|p| *p <= 100);
        /// See [`Self::reduce_pct_core`].
        pub reduce_pct_local: usize = "NIXIE_REDUCE_PCT_LOCAL", 75, |v: Value<'_>| knobs::parse::<usize>(v).filter(|p| *p <= 100);

        // ======== inprocessing and subsumption ========
        /// The effort-relative inprocessing-round schedule: on since
        /// 2026-09-07 (0.83× conflicts geomean); `NIXIE_INPROC_SCHED=0` is the
        /// opt-out. The null arm implies it
        /// ([`Self::inproc_sched_null_implies`]).
        pub inproc_sched: bool = "NIXIE_INPROC_SCHED", true, knobs::on_unless_zero_or_false;
        /// Whether `NIXIE_INPROC_SCHED_NULL` is set to anything but empty
        /// or `0`: the null arm turns the schedule on whatever
        /// `NIXIE_INPROC_SCHED` says.
        pub inproc_sched_null_implies: bool = "NIXIE_INPROC_SCHED_NULL", false, knobs::on_if_nonzero;
        /// The effort schedule's matched null (budgets from the window two
        /// rounds earlier).
        pub inproc_sched_null: bool = "NIXIE_INPROC_SCHED_NULL", false,
            |v: Value<'_>| v.map(|v| !v.is_empty() && v != "0" && !v.eq_ignore_ascii_case("false"));
        /// Restore cadical's `vivifythresh` skip (`NIXIE_INPROC_VIVSKIP=1`);
        /// off: budgeted vivify runs, never threshold-skipped.
        pub vivify_skip: bool = "NIXIE_INPROC_VIVSKIP", false, knobs::on_if_one_or_true;
        /// The dirty-set subsumption schedule's mode (`NIXIE_SUBSUME2=0|1|2`:
        /// full, recency, random slice); unset picks by the arms below.
        pub subsume2: Option<u8> = "NIXIE_SUBSUME2", None,
            |v: Value<'_>| match v {
                Some("0") => Some(Some(0)),
                Some("1") => Some(Some(1)),
                Some("2") => Some(Some(2)),
                _ => None,
            };
        /// The dirty schedule's matched null (the dirty set replaced by a
        /// random draw).
        pub subsume2_null: bool = "NIXIE_SUBSUME2_NULL", false, knobs::on_if_one_or_true;
        /// Every K-th subsume round schedules everything (K ≥ 1; 0: never).
        pub subsume2_fullk: u64 = "NIXIE_SUBSUME2_FULLK", 0, |v: Value<'_>| knobs::parse::<u64>(v).filter(|k| *k >= 1);
        /// The hot-literal probabilistic connect, in per-mille (0: off).
        pub subsume2_hotp: u64 = "NIXIE_SUBSUME2_HOTP", 0,
            |v: Value<'_>| knobs::parse::<u64>(v).filter(|p| *p > 0 && *p <= 1000);
        /// Probing effort, in per-mille of the accumulated search ticks.
        pub probe_permille: u64 = "NIXIE_PROBE_PERMILLE", PROBE_EFFORT_PERMILLE, knobs::parse;
        /// The wide probe schedule (both polarities of a variable, more
        /// binary roots): on; `NIXIE_PROBE_WIDE=0` restores the legacy one.
        pub probe_wide: bool = "NIXIE_PROBE_WIDE", true, knobs::on_unless_zero;
        /// Probe the second polarity of a root too: `NIXIE_PROBE_BOTH=0`
        /// arms it (the variable's historical reading, kept as measured);
        /// unset probes the richer polarity only.
        pub probe_both: bool = "NIXIE_PROBE_BOTH", false, knobs::on_if_zero;

        // ======== the watch lists ========
        /// The CSR watch representation's arms: the swapped-dual scan, the
        /// CSR reader, and the CSR as the only live representation
        /// (`NIXIE_CSR_SCAN`, `NIXIE_CSR_READ`, `NIXIE_CSR_B`, each `1`).
        pub csr_scan: bool = "NIXIE_CSR_SCAN", false, knobs::on_if_one_or_true;
        /// See [`Self::csr_scan`].
        pub csr_read: bool = "NIXIE_CSR_READ", false, knobs::on_if_one_or_true;
        /// See [`Self::csr_scan`]; the flip reverted (geomean +16 %
        /// instructions over the standing corpus), the arm kept.
        pub csr_b: bool = "NIXIE_CSR_B", false, knobs::on_if_one_or_true;
        /// The AVX2 leading-run prefilter of the watch-list scan: on where
        /// AVX2 is; `NIXIE_NO_SIMD=1` opts out.
        pub simd_prefilter: bool = "NIXIE_NO_SIMD", true, |v: Value<'_>| knobs::on_if_one(v).map(|b| !b);

        // ======== the random stream ========
        /// The core's seed (`NIXIE_SAT_SEED=<u64>`, trimmed; unparseable is
        /// unset): the state the xorshift64 stream starts from at every
        /// solve, behind random decisions and polarities, rephase and the
        /// walks.  Unset is [`crate::DEFAULT_RNG_SEED`].  A solver takes it
        /// at its construction ([`crate::Solver::with_config`]), so every
        /// front end that carries the table – the DIMACS paths and the
        /// SMT path's embedded core alike – searches the seed's trajectory
        /// with no other read: the seed replication of
        /// `spec/system/measurement.md` §2.2 (issue #294).  The value is
        /// the state itself, as the DIMACS paths have read it since; `0`
        /// is xorshift64's fixed point, a stream that never moves, so seeds
        /// start at 1.
        pub rng_seed: Option<u64> = "NIXIE_SAT_SEED", None, |v: Value<'_>| Some(knobs::parse_trim::<u64>(v));
    }
}

impl SatKnobs {
    /// The subsumption schedule a dirty-set round runs: the mode the
    /// variable names, else recency when an arm implies it, else the
    /// random slice (the measured default, 0.908× conflicts vs the full
    /// scan).
    #[must_use]
    pub(crate) fn subsume_schedule(&self) -> SubsumeSchedule {
        match self.subsume2 {
            Some(0) => SubsumeSchedule::Full,
            Some(1) => SubsumeSchedule::Recency,
            Some(2) => SubsumeSchedule::RandomSlice,
            _ => {
                if self.subsume2_null || self.subsume2_fullk > 0 || self.subsume2_hotp > 0 {
                    SubsumeSchedule::Recency
                } else {
                    SubsumeSchedule::RandomSlice
                }
            }
        }
    }
}
