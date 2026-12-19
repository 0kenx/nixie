# Handoff – four rows of the #215 performance backlog: one knob landed, one slice that would not converge, and what it taught

**Handoff** – 2026-12-19, on `main` @ `c961ccaf`. It continues
[`../studies/2026-12-19-store-chain-remeasure.md`](../studies/2026-12-19-store-chain-remeasure.md)
(§1–§9.3) and
[`../studies/2026-12-18-deferred-split-wisa-losses.md`](../studies/2026-12-18-deferred-split-wisa-losses.md);
the landing bar is [`spec/system/verification.md`](../../../spec/system/verification.md),
and the tracker is #215 (18 checked / 24 open). Rows worked: #145, #147,
#148, #158. Issues opened: #235, #246.

## Read this first

Four facts cost the most to learn today. Each one invalidated an earlier
conclusion of mine.

1. **A knob is not read from the environment inside a test.** Knobs are
   declared literals in `SolverKnobs::default()`; only the CLI's
   `from_env()` reads the environment, and a `Context` built in a test, or
   the CHC engine's solver, gets the defaults. `NIXIE_X=1 cargo test` runs
   with the knob off. To run the suite with a knob on, flip its declared
   default in a scratch build and run
   `cargo nextest run --workspace --all-features --lib --bins --tests --no-fail-fast`
   (the `just test` recipe stops at the first failure). Then restore.
2. **`Simplex::set_lower_value` and `set_upper_value` are not monotone.** A
   weaker bound replaces a stronger one. The "weaken-lo" tripwire in front
   of them only logs. Harmless on the row path, where every atom keeps its
   own slack pinned at 0; not harmless on a shared column.
3. **Seconds are not evidence on the shared box** (load 15–55 on 20 cores
   all day). Conflicts, decisions, lemmas and rounds are deterministic.
   Retired instructions are too, once pinned to the P-cores:
   `taskset -c 0-7 perf stat -e instructions -x, -o F BIN …`, summing the
   `cpu_atom` and `cpu_core` lines (a hybrid CPU; unpinned, the counts move
   by 30 %). Repeated runs then agree to the digit.
4. **Another session prunes worktrees**, committing stray work there as
   `wip` first. Build outside the tree
   (`CARGO_TARGET_DIR=/media/data/proj/nixie-target-gap`), commit and push
   often, land with `git push origin HEAD:main`. The main checkout is that
   session's; it carried 20 uncommitted files for most of the day.

## What landed

* **`99b997cb` – `perf`: `NIXIE_DL_ANY_ENDPOINT`, off by default (#147,
  #158).** Under a declared `QF_AUFLIA` the sparse difference engine runs
  beside the simplex and `diff_primary_check` takes any `Int`-sorted term
  as an endpoint, so an order cycle through an application-valued read
  point is refuted when it closes instead of by the LP solve at the final
  check. Tests: `nixie-solver/tests/store_chain_order_cycles.rs` with
  `tests/fixtures/store-chain-base-sat-16.smt2`; each half of the rule was
  reverted in turn and the first test failed both ways. The knob's row is
  in `agent/memory/guides/environment.md`.
* **`bench/store_chain/gen.py`** (`d235b470`): the store-chain cells of
  #158, three families (`base`, `rep`, `alias`), each with a `sat` and an
  `unsat` twin, and `--sorts uf` to take arithmetic out with every
  assertion kept.
* **Docs only**, the rest of the day: `ea7be8da`, `1515a2af`, `ec7ba89a`,
  `8a2bef66`, `af115eea`, `c21d462c`, `c961ccaf`.
* Nothing else in the solver changed. Three diffs exist off-tree (below).

## Per row

**#145 – the `wisas` slowdown under the deferred split.** The rule "defer
only when both sides are passive" was measured and rejected: the gains and
the losses are the same kind of pair (Hash back at `main`'s conflicts, the
twelve QF_UFIDL gains time out, seven of nine `wisas` cells 1.6–8×).
`NIXIE_EQ_DEFER_SPLIT_UFLIA` stays off. The two designs left are in #235.

**#158 – the store chains, remeasured.** The issue's own ladder (`ax_N`,
uninterpreted sorts) is 102 conflicts at N = 32 against 99,856 when it was
filed, and under 1,000 through N = 40. Lemmas are 434 there against the
128 target, and the pass still instantiates one store pair per round. The
`unsat` twins meet both targets (one conflict, 4N + 2 lemmas). With `Int`
elements the same chains cost 22,037 conflicts at N = 32 against 102:
**901 of 1,045 at N = 16 are order cycles among the indices and the read
point, found only by the LP solve at the final check**, because in a general
LIA mix no difference engine runs and the simplex's feasibility pass is
deferred to the final check. The eager simplex solve was sized and is not
worth retrying (tenfold in wall at N = 32). The knob above is the cheap
form. The two corpus cells that opened the issue
(`storecomm_invalid_t1_pp_nf_ai_00050_008`,
`…t3_pp_nf_ai_00060_002`) stay `unknown` at 120 s with the knob on.

**#147 – the knob's evidence.** Counters, switch on: decisions 4–8× lower
on the store chains and `dlx-dmem` (N = 24: 4.6 M → 756 K), conflicts 13–35 %
lower on the chains, `pp-invariant` 92 → 284. Sound: the CLI differential
on QF_AUFLIA (a 30-cell sample, model validation) 0 disagreements, 0
invalid models; the suite with the declared default flipped, 10,674 of
10,674. Not shown: any wall on a quiet machine, a whole-logic A/B, an
explanation of `pp-invariant`. That is #246, and it decides the default.

**#148 – a single-variable atom as a bound on its own column: not landed.**
The issue's first acceptance was met by a version that was wrong: `growing`
within 2 % of the zero-constant control (5.45 G against 5.57 G at 500
checks), because that version skipped the work. It lost constraints (fact
2): `x = 0 ∧ x ≥ 11` answered `unknown`. Three correct variants were built
(`outputs/s148/column_bound_v2.patch`, `_v3.patch`), with the knob refusing
a weaker bound, replanting the crossings of row-less columns at `check()`
and the probe, and normalising the assignment. None recovers the gain
(`growing_1000`: off 32.88 G, on 32.31 G at best; the control 21.93 →
30.51 G), and all fail one TLA+ checker test with a model that does not
satisfy the formula (caught by the checker's replay, never a wrong answer).
That failure is not an unsnapped column: it survives a normalisation that
precedes every read. It is in how a datatype's selector term gets its
value.

## Gates

On `99b997cb`'s tree: `just verify`, `just test` (10,674 run, all passed),
`just test-doc`, `env-gate`, `doc-gate`. The suite with the knob genuinely
on (fact 1): 10,674 of 10,674. The #148 variants were never gated for
landing; the best of them passes 10,716 of 10,717 with its default flipped.

## Artifacts (dev box, gitignored)

* Binaries, `outputs/s215/bin/`: `nixie-s145i` (`708feb64c5812a5e`, `main`
  before the knob); `nixie-s147b` (`f6a5453c8616eea3`, the landed knob's
  solver source); `nixie-s148a` (the #148 column bound, first version, the
  wrong one). `nixie-s158b`–`e`, `nixie-s147a` are instrumented
  experiments: do not reuse as baselines.
* Diffs: `outputs/s148/column_bound{,_v2,_v3}.patch`,
  `outputs/s147/any_endpoint.patch`.
* #158: `outputs/s158/` – `gen/`, `gen_mix/`, `gen_uf/`, `z3.txt` (z3's
  verdict per cell), `measure.py`, the TSVs; the issue's ladder is
  `outputs/perf-scan-2026-12-06/arr/gen/ax_N.smt2`.
* Measurement: `outputs/s215/bv_ab.py BASE CAND CAP JOBS LIST TSV`,
  `outputs/s215/verify_verdict_changes.py TSV CAND [CAP]`,
  `outputs/s215/check_model.py FILE [BIN]`. Differentials:
  `outputs/s147/diff_{off,on,on_final}` (QF_AUFLIA, the knob),
  `outputs/s148/diff_on` (eight QF logics, 180 cells, the #148 first
  version on: clean, and blind to its defect).
* To see every conflict of a run by its site: a temporary `tracing` line at
  each place the theory manager raises one (the recipe is in the study, §5).

## Corrections made during the day

Recorded where they were made, so an older comment is not believed. The
"suite with the switch on" runs reported at `99b997cb` were runs with it
off (fact 1); redone, the claim holds. The "damage confined to the Horn
route" reading of the #148 defect was wrong: it was ordinary QF_LIA, and
the differential was clean only because no sampled cell had the shape. The
tripwire "refuses the write" was wrong twice over (fact 2).

## Next, in order

1. **#246, on a quiet machine** (`uptime` well under 20 cores, nothing of
   ours running): the whole-logic A/B of `NIXIE_DL_ANY_ENDPOINT` on
   QF_AUFLIA's 1,303 cells at a 60 s cap, paired walls on the chains and
   the eight `dlx-*` / `pp-*` cells, `pp-invariant`'s regress, a large
   `distinct`. It decides whether the knob becomes the default.
   **Answered the same day, everything but the walls** –
   [`2026-12-19-dl-any-endpoint-ab.md`](2026-12-19-dl-any-endpoint-ab.md): it
   does not; sound on all 1,303 cells, and × 1.6 the instructions on the
   satisfiable cells, up to × 77 on their unsatisfiable twins.
2. **#148: answer a design question before touching the slice again.** Is a
   local normalisation possible with this simplex's row-value bookkeeping,
   and does the model builder read a column-only bound? Regression for the
   second: `nixie-tla-check` `sequences::a_sequence_variable_holds_every_length_it_is_given`,
   queries dumped with `NIXIE_TLA_DUMP_QUERY=<dir>`. For the first: the
   two-assertion goal and `nixie-theories`'
   `a_column_bound_never_weakens_a_stronger_one`. Then the rest of the
   acceptance: a rows counter, `vhard7`, the LIA probe cells.
3. **#158's lemma count**: 434 at N = 32 against 128, one pair per round.
   The discipline of de Moura & Bjørner that the issue proposes, not
   started.
4. **#235**: the two designs for the `wisas` slowdown.
5. The rest of #215: #150's second half, #165 once the row representation
   settles, the quantifier rows (#168, #167, #166).
