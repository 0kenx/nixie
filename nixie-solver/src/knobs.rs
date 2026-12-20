//! The orchestrator's experiment switches, declared once (ADR 0028).
//!
//! Every `NIXIE_*` variable the orchestrator reads to change what it does
//! is a row of [`SolverKnobs`], carried by
//! [`crate::solver::SolverConfig::knobs`] beside the SAT core's
//! (`nixie_sat::SatKnobs`) and the theories' (`nixie_theories::Knobs`):
//! `nixie_solver::SolverConfig::from_env` fills all three at a solver's
//! construction, and a `Solver` reads them where they are used, so two
//! solvers in one process differ in any switch with no environment change.
//! The diagnostics (a dump, a counter a study arms) are
//! the crate's `diagnostics` table; a trace is a `tracing` target.

use nixie_core::knob_table;
use nixie_core::knobs::{self, Value};

/// How the theory manager propagates arithmetic bounds at assertion time
/// (`NIXIE_BOUND_PROP`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum BoundPropMode {
    /// No assertion-time bound propagation.
    Off,
    /// Propagate the direct bound only (the default since 2026-12-20).
    #[default]
    Direct,
    /// Run the tableau bound pass before each derivation, so a bound it
    /// stores through a tableau row feeds it.  Opt-in: the channel that runs
    /// the pass is armed for QF_UFIDL alone, and there it stored nothing in
    /// 377 million calls under conflict budgets of 1,000 to 20,000; the two
    /// modes' search counters were identical on 595 of the logic's 628
    /// cells, and the pass was most of the run on `QF_UFIDL/pete2`
    /// (study `2026-12-20-bound-prop-tighten-never-stores`).
    Tighten,
}

/// The `NIXIE_BOUND_PROP` row's rule: `off` (or `0`, `false`) is
/// [`BoundPropMode::Off`], `tight` is [`BoundPropMode::Tighten`], and any
/// other set value is [`BoundPropMode::Direct`].
fn bound_prop_mode(v: Value<'_>) -> Option<BoundPropMode> {
    v.map(|v| {
        if v.eq_ignore_ascii_case("off") || v == "0" || v.eq_ignore_ascii_case("false") {
            BoundPropMode::Off
        } else if v.eq_ignore_ascii_case("tight") {
            BoundPropMode::Tighten
        } else {
            BoundPropMode::Direct
        }
    })
}

/// One named value of the `NIXIE_CAPS` list (`name=value,…`), the row's
/// default when the variable or the name is unset.
fn cap_of(v: Value<'_>, name: &str) -> Option<usize> {
    v.and_then(|raw| {
        raw.split(',').find_map(|pair| {
            let (n, value) = pair.split_once('=')?;
            (n.trim() == name)
                .then(|| value.trim().parse().ok())
                .flatten()
        })
    })
}

knob_table! {
    /// The orchestrator's experiment switches: one row per variable, the
    /// typed default, and the rule an unset variable leaves it at.
    pub struct SolverKnobs {
        // ======== preprocessing and dispatch ========
        /// The assertion fold (every assertion through the core rewriter
        /// before the search sees it): on; `NIXIE_ASSERT_FOLD=0` is the
        /// kill-switch.
        pub assert_fold: bool = "NIXIE_ASSERT_FOLD", true, knobs::on_unless_zero;
        /// Decision hint for equality-`ite` lookup tables: bump every table
        /// index's guards `(= index k)` and prefer them true, so the search
        /// selects each table's row before it decides comparisons between
        /// table results (`NIXIE_TABLE_GUARD_HINT=1`; issue #139).
        pub table_guard_hint: bool = "NIXIE_TABLE_GUARD_HINT", false, knobs::on_if_nonzero;
        /// The decision legend prints each variable's term after its kind
        /// (`NIXIE_TRACE_DECISIONS_FULL=1`, with `nixie_sat::decide` tracing),
        /// for attributing a search's decisions to the input's own atoms.
        pub trace_decisions_full: bool = "NIXIE_TRACE_DECISIONS_FULL", false, knobs::on_if_nonzero;
        /// The embedded core's BVE and ELS over the frozen set: on since
        /// the freeze-set study; `NIXIE_FREEZE_COLLAPSE=0` disables.
        pub freeze_collapse: bool = "NIXIE_FREEZE_COLLAPSE", true, knobs::on_unless_zero;
        /// Defer the blast of deferred bit-vector eliminations
        /// (`NIXIE_BV_DEFER_BLAST=1`).
        pub bv_defer_blast: bool = "NIXIE_BV_DEFER_BLAST", false, knobs::on_if_nonzero;
        /// Eliminate unconstrained bit-vector terms in the pure-BV dispatch:
        /// on; `NIXIE_BV_ELIM_UNCNSTR=0` restores them.
        pub bv_elim_uncnstr: bool = "NIXIE_BV_ELIM_UNCNSTR", true, knobs::on_unless_zero;
        /// The CEGAR abstraction's minimum multiply width: 32;
        /// `NIXIE_BV_CEGAR=0` disables the abstraction.
        pub bv_cegar_min_width: u32 = "NIXIE_BV_CEGAR", 32, |v: Value<'_>| Some(match v {
            Some("0") => 0,
            _ => 32,
        });
        /// The CEGAR abstraction's division width: off (a measured
        /// negative); `NIXIE_BV_CEGAR_DIV=<width>` enables.
        pub bv_cegar_div_width: u32 = "NIXIE_BV_CEGAR_DIV", 0,
            |v: Value<'_>| Some(v.and_then(|s| s.parse().ok()).unwrap_or(0));
        /// Skip the parity-lemma derivation on the pure-BV path
        /// (`NIXIE_BV_NO_PARITY`).
        pub bv_no_parity: bool = "NIXIE_BV_NO_PARITY", false, knobs::on_if_set;
        /// The bit-vector preprocessor's simplification cascade: on;
        /// `NIXIE_BV_SIMCASCADE=0` or empty disables.
        pub bv_simcascade: bool = "NIXIE_BV_SIMCASCADE", true, knobs::on_unless_zero_or_empty;
        /// Force the preprocessor's shift wiring (`NIXIE_BV_WIRING_FORCE`).
        pub bv_wiring_force: bool = "NIXIE_BV_WIRING_FORCE", false, knobs::on_if_set;
        /// Unified bit-blasting for eligible generations: on;
        /// `NIXIE_BV_UNIFIED=0` or empty disables.
        pub bv_unified: bool = "NIXIE_BV_UNIFIED", true, knobs::on_unless_zero_or_empty;
        /// Pure QF_BV goals route through the unified core: on; the typed
        /// `SolverConfig::bv_dispatch_unified` overrides it, and
        /// `NIXIE_BV_DISPATCH_UNIFIED=0` or empty is the opt-out.
        pub bv_dispatch_unified: bool = "NIXIE_BV_DISPATCH_UNIFIED", true, knobs::on_unless_zero_or_empty;
        /// A goal over only `=`, `extract`, `concat` and numerals is read as
        /// pure equality logic over slices of its variables and refuted by
        /// plain SAT, with no circuit built (issue #176): on;
        /// `NIXIE_BV_EQFRAG=0` restores the blast.  Only a refutation is
        /// taken from it; anything else is decided as before.
        pub bv_eqfrag: bool = "NIXIE_BV_EQFRAG", true, knobs::on_unless_zero;
        /// An assertion the bit-vector ask decides on its own – refuted, or
        /// a tautology by its bounds – is encoded as that constant before
        /// the unified link installs anything, so it costs no bit-blast
        /// (issues #171 and #178): on; `NIXIE_BV_ASSERT_ASK=0` restores the
        /// blast.  Where nothing is decided nothing changes.
        pub bv_assert_ask: bool = "NIXIE_BV_ASSERT_ASK", true, knobs::on_unless_zero;

        // ======== the theory combination ========
        /// The LIA branch channel's matched null (`NIXIE_LIA_BRANCH_NULL`).
        pub lia_branch_null: bool = "NIXIE_LIA_BRANCH_NULL", false, knobs::on_if_set;
        /// Keep the theories' state across a restart (`NIXIE_NO_RESTART_RESYNC`).
        pub no_restart_resync: bool = "NIXIE_NO_RESTART_RESYNC", false, knobs::on_if_set;
        /// Skip the size-split of a bag model's measured values
        /// (`NIXIE_NO_SIZE_SPLIT`).
        pub no_size_split: bool = "NIXIE_NO_SIZE_SPLIT", false, knobs::on_if_set;
        /// The MBQI constructor enumeration's matched nulls (`NIXIE_MINT_NULL`;
        /// `NIXIE_CT_NULL`): a seed each.
        pub mint_null: Option<u64> = "NIXIE_MINT_NULL", None, knobs::opt_parse;
        /// See [`Self::mint_null`].
        pub ct_null: Option<u64> = "NIXIE_CT_NULL", None, knobs::opt_parse;
        /// Relevancy in the SAT core's search (`NIXIE_SAT_RELEVANCY`): a
        /// variable every clause of which is satisfied is left undecided,
        /// as z3's `th_relevancy` leaves it.  `1`: the assignment is
        /// completed before the theories' final check, one decision level a
        /// variable (correct, and about the cost of the plain search: the
        /// completed atoms reach the theory and are refused there); `2`: no
        /// completion – the theories and the model builder see the partial
        /// assignment (15–130× on a satisfiable array update, and a reader
        /// of a total assignment may then refuse the model: `unknown`, never
        /// a wrong `sat`, the honesty net reads every one).  A study arm.
        pub sat_relevancy: u8 = "NIXIE_SAT_RELEVANCY", 0,
            |v: Value<'_>| Some(match v {
                Some("2") => 2,
                Some("1") | Some("on") | Some("true") => 1,
                _ => 0,
            });
        /// Derive arithmetic bound propagations as rows (`NIXIE_APROP_ROW=1`);
        /// and the level the derived propagation is re-verified at
        /// (`NIXIE_APROP_ROW_VERIFY`: `1` on, `2` with a clause dump, `3`).
        pub aprop_row: bool = "NIXIE_APROP_ROW", false, knobs::on_if_one;
        /// See [`Self::aprop_row`].
        pub aprop_row_verify: u8 = "NIXIE_APROP_ROW_VERIFY", 0,
            |v: Value<'_>| Some(match v {
                Some("3") => 3,
                Some("2") => 2,
                Some("1") | Some("on") | Some("true") => 1,
                _ => 0,
            });
        /// Re-verify each arithmetic propagation by an LP probe: `0` off;
        /// `NIXIE_APROP_VERIFY=1` the probe, `2` the probe and a dump of the
        /// first propagation clauses.
        pub aprop_verify: u8 = "NIXIE_APROP_VERIFY", 0,
            |v: Value<'_>| Some(match v {
                Some("2") => 2,
                Some(_) => 1,
                None => 0,
            });
        /// A numeric equality through its two bounds, Z3's `arith.eq2ineq`
        /// (`NIXIE_EQ2INEQ=1`), under a declared `QF_IDL` only: `(a = b) ↔
        /// (a ≤ b ∧ a ≥ b)` over two comparison atoms, no strict one minted.
        /// Measured on the QF_IDL corpus at 10 s: 1,252 → 1,326 solved with
        /// no verdict flip, the gains in the job-shop, qlock and scheduling
        /// families and the losses in `Averest/buble_sort` (3 → 8,360
        /// conflicts) and a few queens cells; off until the losing shape is
        /// understood (`agent/memory/studies/2026-12-15-dl-equality-bounds.md`).
        pub eq_bounds: bool = "NIXIE_EQ2INEQ", false, knobs::on_if_nonzero;
        /// The strict split of a numeric equality with a passive side – an
        /// atom under no arithmetic operator – is deferred in QF_UFIDL: no
        /// trichotomy when asserted, one when a final check finds the
        /// disequality asserted with both sides at one model value (issue
        /// #145, first slice).  On since that slice's measurement: the whole
        /// logic at 10 s decides 12 more cells and loses none.
        /// `NIXIE_EQ_DEFER_SPLIT=0` opts out.
        pub eq_defer_split: bool = "NIXIE_EQ_DEFER_SPLIT", true, knobs::on_unless_zero_or_false;
        /// The same rule in QF_UFLIA, off: the whole logic at 10 s decides
        /// 88 more cells (73 of them Hash) and loses 58 satisfiable Wisa
        /// goals to the published-model net.  `NIXIE_EQ_DEFER_SPLIT_UFLIA=1`
        /// opts in.
        pub eq_defer_split_uflia: bool = "NIXIE_EQ_DEFER_SPLIT_UFLIA", false, knobs::on_if_nonzero;
        /// The sparse difference engine under a declared `QF_AUFLIA`, taking
        /// any `Int`-sorted term as an endpoint (#147, #158).  Off.  There, as
        /// in every general LIA mix, no difference engine runs and an order
        /// cycle among the indices and an application-valued read point is
        /// found only by the LP solve at the final check: on a store chain
        /// of 32 stores, 901 of 1,045 conflicts at 16.  On, the search takes
        /// 4–8 times fewer decisions on those chains and on `dlx-dmem`, and
        /// `pp-invariant` 92 → 284 conflicts.  `NIXIE_DL_ANY_ENDPOINT=1`
        /// opts in.
        pub dl_any_endpoint: bool = "NIXIE_DL_ANY_ENDPOINT", false, knobs::on_if_nonzero;
        /// How bounds propagate at assertion time: `Direct` (the default),
        /// `Tighten` (`=tight`, the tableau bound pass before each derivation)
        /// or `Off`.
        pub bound_prop: BoundPropMode = "NIXIE_BOUND_PROP", BoundPropMode::Direct, bound_prop_mode;

        // ======== the capability caps (`NIXIE_CAPS=name=value,…`) ========
        /// Set elements derived per reduction.
        pub set_derived_elements: usize = "NIXIE_CAPS", 24, |v: Value<'_>| cap_of(v, "set_derived_elements");
        /// Set pairs examined per reduction. A pair whose witness is lazy
        /// costs a congruence implication per element and no element of its
        /// own, so the budget counts more pairs than when each minted a
        /// witness: a function into sets read at six steps, paired with the
        /// skolems and unions of every step, is a thousand pairs.
        pub set_pair_budget: usize = "NIXIE_CAPS", 4096, |v: Value<'_>| cap_of(v, "set_pair_budget");
        /// Axioms a reduction mints before it declines as incomplete
        /// instead: past it the query is `Unknown` either way, and minting
        /// on is what runs out of memory.
        pub set_axiom_budget: usize = "NIXIE_CAPS", 200_000, |v: Value<'_>| cap_of(v, "set_axiom_budget");
        /// Sets per cone in the cardinality reduction. A transition adds
        /// one set and one twin per assigned set variable per disjunct, so
        /// a six-disjunct transition over three set variables is a cone of
        /// forty-one; the cap keeps the count where that is `Unknown` only
        /// for cones far past any transition's.
        pub set_cone_sets: usize = "NIXIE_CAPS", 192, |v: Value<'_>| cap_of(v, "set_cone_sets");
        /// Elements per count in the cardinality reduction.
        pub set_count_elements: usize = "NIXIE_CAPS", 24, |v: Value<'_>| cap_of(v, "set_count_elements");
        /// Bag elements per reduction.
        pub bag_elements: usize = "NIXIE_CAPS", 24, |v: Value<'_>| cap_of(v, "bag_elements");
        /// Bag pairs examined per reduction.
        pub bag_pairs: usize = "NIXIE_CAPS", 128, |v: Value<'_>| cap_of(v, "bag_pairs");
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    #[test]
    fn bounds_propagate_the_direct_bound_unless_asked_to_tighten() {
        assert_eq!(SolverKnobs::default().bound_prop, BoundPropMode::Direct);
        assert_eq!(bound_prop_mode(None), None);
        assert_eq!(bound_prop_mode(Some("")), Some(BoundPropMode::Direct));
        assert_eq!(bound_prop_mode(Some("1")), Some(BoundPropMode::Direct));
        assert_eq!(bound_prop_mode(Some("tight")), Some(BoundPropMode::Tighten));
        assert_eq!(bound_prop_mode(Some("TIGHT")), Some(BoundPropMode::Tighten));
        assert_eq!(bound_prop_mode(Some("off")), Some(BoundPropMode::Off));
        assert_eq!(bound_prop_mode(Some("0")), Some(BoundPropMode::Off));
        assert_eq!(bound_prop_mode(Some("FALSE")), Some(BoundPropMode::Off));
    }
}
