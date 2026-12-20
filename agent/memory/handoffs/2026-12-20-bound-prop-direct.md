# Handoff – the assertion-time bound pass never stores; `NIXIE_BOUND_PROP` defaults to `Direct`

**Handoff** – 2026-12-20, on `main` @ `320b0182` plus this tree. It continues
[`2026-12-19-dl-engine-relaxation.md`](2026-12-19-dl-engine-relaxation.md)
(its first "next") and records
[`../studies/2026-12-20-bound-prop-tighten-never-stores.md`](../studies/2026-12-20-bound-prop-tighten-never-stores.md).
Rows worked: #260 (its second half answered, its first half re-scoped). Not
touched: #145, #147, #148, #150, #152, #158, #235, #261–#264, the rest of
#215. Issues opened: none.
Continued by [`2026-12-20-delta-acc.md`](2026-12-20-delta-acc.md): its
first "next" is measured and its first cut landed.

## Read this first

Seven things cost the most to learn today.

1. **The 133 passes a conflict were one site's, and none of them stored.**
   All 267,458 passes of `c7idw_s` at 2,000 conflicts are the atom-forcing
   channel's (`derive_arith_bound_propagations`, `combine.rs`): one per call,
   the fixpoint never past its first pass, `storing=0`. Over QF_UFIDL:
   377,002,084 channel passes in the 595 cells that finished under a
   budget, 0 stores at that site.
2. **So the two modes are the same search, and only `Tighten` is expensive.**
   `derive_expr_bound_reasons` ignores its `tighten` argument: it reads the
   prop tracker's bound first and the simplex's own second, and the modes
   differ only if the channel's pass has STORED into the second. Measured:
   identical verdict and counters on 595 of the 628 QF_UFIDL cells under a
   budget (the 33 `vlsat3_l*` cells outrun every budget tried: #264's
   family) and on 214 QF_UFLIA cells; `c7idw_s` × 0.359 in instructions,
   `f7b` 0.608, `c6n` 0.600.
3. **The channel is armed for the declared logic QF_UFIDL alone**
   (`bound_prop_armed`). The knob is inert in every other logic by
   construction, so QF_UFIDL is the whole evidence and no wider sweep can
   add to it.
4. **An instrumented binary built on a default change has the NEW default.**
   The first classification run read `calls_aprop=0` on a storing cell and
   looked like a contradiction; it was `Direct` running. Ask for `tight`.
5. **A sweep's "storing" column counts every site.** My first reading of the
   table – "the pass stores on 25 cells" – was that column at all sites.
   Classified by site on the 138 storing cells: all 65,238 stores are the
   final check's fixpoint, which both modes run.
6. **The box's load decides the budget; say which one ran.** At a load of
   85–95 a 20,000-conflict budget produced more wall rows than evidence.
   Lowered to 5,000 and then 1,000 for the hardest cells, stated per logic.
   And a runner must survive its own cap: the first one crashed at its
   first `wall` cell, twice.
7. **Stop your own background runs before the full suite** – by explicit
   PID, `SIGSTOP`, resume after. The box was at 50 with my sweeps on it;
   paused, the suite passed whole.

## What landed

One default, in `nixie-solver/src/knobs.rs`: `SolverKnobs.bound_prop` is
`BoundPropMode::Direct` (it was `Tighten`). The row's rule is a named
function, `bound_prop_mode`, with its spellings pinned by a unit test
(`off`/`0`/`false` → `Off`, `tight` → `Tighten`, anything else set →
`Direct`, unset → the default). `=tight` opts back in. Comments corrected
where they described the old mode (`combine.rs`:
"`tighten = false` uses only directly-asserted bounds" was false);
`agent/memory/guides/environment.md` carries the new default.

A second commit rides along and is not this change's: three rustdoc links
of `main`'s TLA+ commit, which had made `just verify` red (Gates).

Measured (pinned retired instructions at 2,000 conflicts, counters identical
on every cell; `smt_probe_ab.sh` against `main`'s binary):

| cell | before → after | ratio |
|---|---|---:|
| QF_UFIDL `pete2/c7idw_s` | 14.266 G → 5.125 G | 0.359 |
| QF_UFIDL `pete2/f7b` | 13.027 G → 7.918 G | 0.608 |
| QF_UFIDL `pete2/c6n` | 6.697 G → 4.021 G | 0.600 |
| QF_UFIDL `vlsat3_f30` | 1.480 G → 1.293 G | 0.873 |
| the other 24 probe cells | – | 0.9998 – 1.0039 |

Geomean 0.9257 over the 28. The three `pete2` cells are in
`bench/perf_gate/smt_probe_cells.txt`; the baseline stays pinned: no counter
moved, so `BASELINE` is not re-pinned.

## Gates

* `just verify`: green on this tree (build, clippy, the gates, `no_std`,
  the wasm profiles, member-check) – before and after the rebase onto
  `8c0ac5fd`. That `main` was red: its TLA+ commit `1a67b99a` broke
  `cargo doc --workspace` with three intra-doc links (a renamed method, and
  two public docs linking a private module), so no tree on it could verify.
  Landed beside this change as its own commit, three links, documentation
  only: `docs(nixie-tla-check, nixie-tla-syntax)`.
* `just test`: 10,746 run, 10,746 passed (8 slow), 21 skipped, at a load of
  50 with my own background runs stopped; on the rebased tree, at a load of
  18, **10,753 run, 10,753 passed (6 slow), 21 skipped**. `just test-doc`:
  green on both.
* `main`'s three new commits touch no solver or CLI crate, and the release
  build of the final tree has a `.text` byte-identical (sha256) to the
  gated binary, `bin/nixie-bpdirect`: the comment edits after the gates
  changed no code.
* `run_gate.sh`: PASS against the pinned baseline `750bab4b` (conflicts
  0.729, decisions 0.825, n = 9 – the figures of `53fdc9fc`; no gate cell
  reaches the channel) and against `main`'s binary (1.000 / 1.000 on every
  cell).
* `smt_probe_ab.sh` against `main`: 28 cells, verdicts and counters
  identical, instructions 0.9257.
* `paired_instructions.sh` against `main`, `GATE_CAP=600`: 12 cells, every
  conflict pair identical, geomean 1.0000. (At the default cap of 150 s it
  cut the candidate on `WS_500_16_90_70` under a load of 90 and reported a
  verdict mismatch; alone, both binaries answer `sat` at 2,242,490
  conflicts, 1.0000.)
* The knob against itself, one binary, under a budget (`kab2.py`): QF_UFIDL,
  628 cells – **595 identical, 0 different, 33 not covered** (581 at 20,000
  and 5,000 conflicts; 12 more at 1,000 conflicts; 2 at 1,000 decisions; the
  33 `vlsat3_l*` outrun every budget tried), 377,002,084 channel passes in
  the identical cells; QF_UFLIA, 221 cells – 214 identical, 0 different, 7
  wall-capped. The store census: the 138 cells with storing passes at any
  site, with `tight`: 0 stores at the channel's site.
* `bench_diff.py`, the 270-cell sample with model validation, z3 4.16.0,
  `main` first and this tree against it: `main` 187 solved, 187 agree, 0
  disagreements, 94 of 94 models valid; this tree 186 solved, 186 agree, **0
  disagreements**, 93 of 93 valid. The one fewer is
  `QF_AUFLIA/swap/swap_invalid_t3_pp_nf_ai_00010_003` under the 10 s cap –
  a logic the channel is never armed in; pinned and serial both binaries
  answer `sat` with the same counters (12,276 conflicts) in 6.4–8.3 s at a
  load of 40. The harness flags it; it is the box's, and the study says so.

## Per row

**#260 – the tableau bound propagation.** The second half is answered and
landed: the passes were the channel's, one per call, and they never stored;
the default no longer runs them. The first half – a dense integer-variable
marker and a direct index for `tableau.get` – is re-scoped: the pass no
longer runs per assertion, and the issue's evidence table attributed the
hashbrown share to the wrong lines (the three `int_vars.contains` sites are
0.01 % of the pass on this cell; direction 2 never runs there). Where the
pass still runs is the final-check round (`solver.rs:841`), the slice-6
machinery of QF_LIA and QF_AUFLIA; whether its probes matter there has not
been measured. The issue is commented with both; whether it closes or stays
for the final-check path is the first "next".

**#264 – `vlsat3_c87`.** Not investigated. Unchanged by this landing: the
cell's trillions are spent before any theory, in the SAT side's propagation.

**#147, #261, #262, #263, #152** – the difference engine and its resync: not
touched; their entries in the previous handoff stand. With the pass gone,
a toggle on `diff_primary_check` collects 1.08 G of `c7idw_s`@200's 2.12 G
by callgrind, but 517 M of both are the `memset` artifact: natively about
567 M of 1,603 M, **35 %** (it was 28.5 % of a run 2.6 times larger). The
engine is the cell's largest block, and its rows are the next targets after
#264. A flat profile will not show the block – the engine's cost is spread
over many small functions; only a toggle does, and its total carries the
`memset` artifact with it.

**#246 / the knob.** Unchanged: off.

**#145, #148, #150, #158, #235** – not touched.

## Corrections made during the day

* The study's first draft of §1 split the pass into "26 % walk, 70 %
  re-derivation" from a mis-sorted line listing. Corrected in it: what the
  profile attributes by line is stated, and the split is said to be
  unresolved.
* "The pass stores on 25 cells" (read this first, 5).
* `paired_instructions.sh`'s verdict mismatch (Gates).

## Artifacts (dev box, gitignored, `outputs/s246/bp/`)

In the study's §7. The previous handoff's `cg/lines.py` there is this day's:
`cg/lines.py FILE SECTION TOP SHIFT` reads one auto-annotated file of a
`callgrind_annotate --auto=yes` output by its `-- line N ---` headers (the
profile's line numbers are the binary's; shift them to the current file).

## Next, in order

1. **Done 2026-12-20** – measured on nine QF_LIA cells, two QF_AUFLIA and
   three QF_UFLIA cells: 0.00 – 0.94 % in QF_LIA, 28 % of
   `QF_UFLIA/wisas/xs_8_13`. The pass stands, re-aimed at its arithmetic;
   the first cut landed
   ([`2026-12-20-delta-acc.md`](2026-12-20-delta-acc.md)). What the item
   said: **Decide #260's fate with a measurement**: toggle-collect on
   `propagate_bounds_in` at the final check, on a QF_LIA and a QF_AUFLIA
   cell of the probe corpus (the study's method, `--profile perf`). If the
   pass is still a large share there, its first half stands on that path; if
   not, close the issue.
2. **#264**, then **#261**: the two P2s of the tracker note. #262 and #263
   are P3, unchanged in content: the difference engine is 35 % of `c7idw_s`
   natively, the cell's largest block.
3. **`=tight`**: kept as the opt-in for this landing. It is armed for
   QF_UFIDL alone, where the census is complete (0 stores); deleting the
   mode is a small, separate landing if nobody opts in.
4. The previous handoff's items 3 and 6: the identity passes over QF_UFIDL
   and QF_IDL for `53fdc9fc` and walls on a quiet box; the resync's
   vocabulary (#263), propagation on the general path (#147), the knob's
   walls (#246), #148's design question, #158's lemma count, #235.
