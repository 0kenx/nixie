# The assertion-time bound pass never stores: `NIXIE_BOUND_PROP` defaults to `Direct`

Measured 2026-12-20. `main` at `320b0182`; the candidate is this tree. It is
the first "next" of
[`../handoffs/2026-12-19-dl-engine-relaxation.md`](../handoffs/2026-12-19-dl-engine-relaxation.md)
(issue #260, its second half: 133 tableau passes for every conflict on
`QF_UFIDL/pete2`). The landing bar is [`spec/system/verification.md`](../../../spec/system/verification.md)
§1.4 and [`spec/system/measurement.md`](../../../spec/system/measurement.md)
§2: a default is a solving-path change.

**What landed.** One default: `SolverKnobs.bound_prop` is `Direct`, no
longer `Tighten`. In `Tighten` the atom-forcing channel
(`TheoryManager::derive_arith_bound_propagations`) ran the tableau bound pass
(`Simplex::propagate_bounds_in`) to a fixpoint before each of its
derivations; in `Direct` it does not. **Nothing moves** – the two modes in
one binary, verdict and every counter identical on 595 of the 628 cells of
QF_UFIDL under a budget (the vhard family among them, 19 of 19; the 33
largest outrun every budget tried, §3) and on 214 cells of QF_UFLIA; and
this tree's binary against `main`'s identical on the project's
probe corpus (28 cells), on the CNF gate corpus (12 cells) and on the perf
gate (§3) – and the instructions fall:

| QF_UFIDL, 2,000 conflicts, pinned (the probe corpus) | before → after | ratio |
|---|---|---:|
| `pete2/c7idw_s` | 14.266 G → 5.125 G | **0.359** |
| `pete2/f7b` | 13.027 G → 7.918 G | 0.608 |
| `pete2/c6n` | 6.697 G → 4.021 G | 0.600 |
| `vlsat3_f30` | 1.480 G → 1.293 G | 0.873 |
| the other 24 probe cells | – | 0.9998 – 1.0039 |

Geomean 0.9257 over the 28. At 200 conflicts the callgrind count of
`c7idw_s` is 5.46 G → 2.12 G (0.389), and the channel's own share of the run
is 0.7 %.

The box ran at a load of 1.8 to 95 on 20 cores; every number below is a
retired instruction count pinned to one P-core, a callgrind count, or a
counter. No wall is evidence.

## 1. Where the 133 passes a conflict came from

The `; stats s6:` line of `c7idw_s` at 2,000 conflicts reads
`passes=267458 scans=267458 rows_skipped=0`, and the issue asked which of two
things makes a pass run every time. A temporary census on the instrumented
binary (`nixie-s6x`, `outputs/s246/bp/s6x-instrumentation.patch`) answers it:

```
; stats s6x: calls_lia=0 calls_check=0 calls_aprop=267458 all=10868 marked=256590
              storing=0 cap_hits=0 rows_visited=9442693
```

1. **One site.** All 267,458 calls come from the atom-forcing channel
   (`combine.rs`, the `if tighten` before the dirty queue drains). The other
   two callers of the fixpoint – the LIA row-propagation path and the
   final-check round – never ran in that prefix.
2. **One pass per call.** `passes == calls`: the fixpoint loop stops after
   its first pass, because `storing=0`: no pass ever stored a bound. The
   "16 passes per check" cap is never approached (`cap_hits=0`).
3. **Why no pass is skipped.** A pass is skipped only when no row was marked
   since the previous one. Rows are marked by every bound write
   (`note_bound_change` → `s6_mark_rows_of`), and the channel's own
   propagations write bounds between its calls; so 96 % of the passes find a
   mark (`marked=256590`) and 4 % a changed global input (`all=10868`). The
   candidate logic is right – the rows' inputs did change – and the
   derivations still find nothing new: on `cxs-bp` and `vlsat3_f30` the
   picture is the same – 0 storing passes in 443,245 over the three cells,
   none of them at another site (`calls_lia=0 calls_check=0`).

What a pass costs there: 22 K instructions (2.854 G over 129,057 passes, the
callgrind profile of the earlier study). By source line, the walk over the
whole `tableau` that finds the marked rows is 267 M (9.3 % of the pass), the
`row_lin_view` probe per candidate 96 M (3.4 %), the materialization probe
21 M, and direction 1's own arithmetic and store test about 120 M (4.2 %);
the rest is library code inlined into the pass – hashbrown's iteration and
probes 468 M (16 %), pointers, slices and `raw_vec` about 1.14 G (40 %), the
rest small – which the profile cannot split between the walk and the
re-derivation of the ~35 marked rows a pass (9,442,693 over 267,458). Direction 2 never runs on
this cell: it needs wide rows, and there are none.

## 2. Why the two modes can differ only when the pass stores

Read in the code, then measured in §3.

1. `derive_expr_bound_reasons` ignores its `tighten` argument (`let _ =
   tighten;`): for each variable of the atom's linear form it takes the prop
   tracker's bound first and the simplex's own second. So `Tighten` and
   `Direct` read the same two stores; they differ only if the channel's pass
   has STORED a bound into the second.
2. A crossing the pass plants is never read from there: both consumers
   (`solver.rs`, `lia.rs`) discard a stale pending crossing before their own
   tighten. And `slice6_consider` writes only into the pass's output vectors;
   the application loop is its one write path, and `applied` counts it.
3. The channel is armed only when the declared logic is QF_UFIDL
   (`bound_prop_armed` in `theory_manager.rs`). In every other logic the one
   call site the knob gates is never reached, so the knob is inert there by
   construction – and measured so: 0 calls on the 214 QF_UFLIA cells.

## 3. Identity, and the store census

**The knob against itself.** One binary (`nixie-s6x`, the default `Tighten`),
each cell run twice back to back – the variable unset, and `direct` – under a
conflict budget; the verdict and the whole `; stats:` line must agree
(`kab2.py`). A run killed by the wall cap is `wall` and never counts.

| logic | cells | identical | different | wall | budget | channel passes | channel stores |
|---|---:|---:|---:|---:|---|---:|---:|
| QF_UFIDL | 628 | 581 | **0** | 47 | 20,000 (152 cells), 5,000 (429) | 370,821,543 | **0** |
| QF_UFIDL, 47 wall cells redone | 12 | 12 | **0** | 35 | 1,000 conflicts | 6,163,899 | **0** |
| QF_UFIDL, 2 of those 35 (`vlsat3_l36`, `l43`) | 2 | 2 | **0** | 33 | 1,000 decisions | 16,642 | **0** |
| QF_UFLIA | 214 | 214 | **0** | 7 | 5,000 | 0 | 0 |

In all: **595 cells identical, 0 different, 377,002,084 channel passes in
them, and no store at the channel's site.** The 33 not covered are
`vlsat3_l*`: a conflict budget cannot bound them (their cost is before the
early conflicts), and they outrun a 900 s cap at 1,000 decisions and 300 s
at 200 and at 25, in both modes – the family of #264, where each of the
first decisions costs a whole-root walk. Not chased further here.

The vhard family, which the `Tighten` default was enabled for, is inside
those cells: 19 of 19 identical at 20,000 conflicts (`vhard.tsv`; vhard2, 3,
4, 5 solved with the same conflicts, decisions and theory propagations in
both modes).

**The store census.** The sweep counts storing passes at every site, and 138
QF_UFIDL cells have them (65,238 in all). To attribute them, the 138 were
re-run with `NIXIE_BOUND_PROP=tight` on a second instrumented binary
(`nixie-s6y`, the classification added to the census): a store at the
channel's site is counted as on a variable some term maps to or on one no
term maps to. **0 and 0 on all 138.** Every storing pass is the final
check's fixpoint (`solver.rs:841`), which runs in both modes and is not
gated by the knob. My first reading of the sweep's table – "the pass stores
on 25 cells" – was this column counted at every site, and wrong.

**The gates, against `main`'s binary** (`nixie-relax4`, the solver of
`53fdc9fc`; `main` at `320b0182` adds a version bump and two handoff pages):

| gate | result |
|---|---|
| `run_gate.sh`, the pinned baseline `750bab4b` | PASS; conflicts 0.729, decisions 0.825, n = 9 (the figures of `53fdc9fc`: no gate cell reaches the channel) |
| `run_gate.sh`, `main` | PASS; 1.000 / 1.000 on every cell |
| `smt_probe_ab.sh`, 28 cells | verdicts and counters identical; instructions geomean 0.9257 |
| `paired_instructions.sh`, 12 CNF cells, `GATE_CAP=600` | every conflict pair identical; 1.0000 |
| `just test` | 10,746 run, 10,746 passed (8 slow), 21 skipped, at a load of 50 |
| `just test-doc` | green |
| `bench_diff.py`, the 270-cell sample, z3 4.16.0, model validation | `main`: 187 solved, 187 agree, 0 disagreements, 94 of 94 models valid. This tree: 186 solved, 186 agree, **0 disagreements**, 93 of 93 valid. The one fewer is `QF_AUFLIA/swap/swap_invalid_t3_pp_nf_ai_00010_003`: a logic the channel is never armed in, so the change cannot touch its search; pinned and serial, both binaries answer `sat` with the same counters (12,276 conflicts, 1,114,844 decisions) in 8.0 / 8.3 s and 8.3 / 6.4 s at a load of 40 – a cell at the harness's 10 s cap, cut in a loaded moment |

Two gate results were the box's, not the change's, and were re-run:
`paired_instructions.sh` at its default `GATE_CAP=150` cut the
candidate on `WS_500_16_90_70` (806 G instructions, 147 s for the baseline
under a load of 90) and reported a verdict mismatch; alone, both binaries
answer `sat` with 2,242,490 conflicts and 1.0000.

## 4. What the history said

`bench/differential/TIMEOUT_RECOVERY_MAP.md` records why `Tighten` became the
default: "VSIDS + tight bound-prop" closed 18 of the 19 vhard cells against
2, and the mode was made default-on for QF_UFIDL. That matrix compared
`tight` with *no* bound propagation; `=1` (`Direct`) against `=tight` appears
only as the 270-cell differential at 8 s, 120 against 121–122 solved, where
vhard7 itself was the +1. Measured now, the propagation that closes the vhard
family is the tracker's: the pass adds no store, and all 19 cells are
identical in the two modes.

## 5. What this leaves

1. **#260's first half – a dense integer-variable marker, a direct index for
   `tableau.get` – is not this cell's cost any more**, and its evidence table
   was wrong about where the hashbrown share goes: the three
   `int_vars.contains` sites cost 0.01 % of the pass on `c7idw_s` (direction
   2 never runs), and the share is the walk over the tableau and the
   candidate lookups. The pass still runs at every final-check round, where
   it is the slice-6 machinery of QF_LIA and QF_AUFLIA. Measured the same
   day in
   [`2026-12-20-final-check-bound-pass.md`](2026-12-20-final-check-bound-pass.md):
   under 1 % on ten QF_LIA cells, 28 % of `QF_UFLIA/wisas/xs_8_13`, and the
   probes about 3 % of it there.
2. `=tight` stays as the opt-in, with its price written in the code.
   Deleting the mode is a separate decision; the channel is armed for
   QF_UFIDL alone, so the census already covers everywhere it can run.
3. `s6_mark_rows_of` still marks rows on every bound write for a pass that,
   on a QF_UFIDL search, no longer reads them before the final check: 0.3 %
   of the after-profile of `c7idw_s`. Not worth a change on its own.
4. **After the change the difference engine is the cell's largest block, at
   about a third.** A toggle on `diff_primary_check` collects 1,083,651,581
   of the run's 2,123,597,247 – but 517,508,701 of that is `memset`
   (128,427 calls: the scratch vectors the engine clears per check),
   callgrind's per-byte artifact. Natively the engine is about 567 M of
   about 1,603 M: 35 %, about the share it had before (28.5 % by callgrind,
   of a run 2.6 times larger). The same toggle under `tight` on this binary
   collects 1,083,675,412: the engine's cost does not depend on the mode.
   (The old toggle total, 1,557,163,551, was taken at `b7440f2e` and
   predates the relaxation of `53fdc9fc`.) A flat profile will not show the
   block – the engine's cost is spread over many small functions; only a
   toggle does, and a toggle total carries the `memset` artifact with it.
   The engine's rows are the next targets on this cell: #261, #262, the
   `spfa_loop` mechanics.
5. Not investigated: a budget of one conflict on `QF_IDL/vlsat3_c87` does not
   end (#264).

## 6. Method notes

* **A sweep runner must survive its own wall cap.** The first `kab2.py`
  indexed past the short tuple a capped run returns and crashed at its first
  `wall` cell, twice; fixed, and the capped cells re-run at a lower budget.
  At a load of 85–95 the 20,000-conflict budget produced more wall rows than
  evidence, so the sweep's budgets were lowered and are stated per logic.
* **A conflict budget cannot bound the `vlsat3_l*` cells**, and neither can
  a decision budget that a box can afford: their first decisions each cost a
  whole-root walk (#264). Thirty-three of QF_UFIDL's 628 cells are therefore
  not covered, and said so.
* **An instrumented binary built on the change has the NEW default.** The
  first classification run read `calls_aprop=0` on a storing cell and looked
  like a contradiction; it was `Direct` running. Ask for `tight`.
* **Stop background runs before the full suite, by explicit PID.** The box
  was at 50 with my own sweeps on it; stopped (`SIGSTOP`, resumed after),
  the suite saw an honest load and passed whole.
* **Read the `memset` line of a toggle total before you quote it.** Nearly
  all of this run's artifact is inside the difference engine; the toggle's
  1.08 G is 0.57 G natively. A first draft of §5.4 put the engine at 69 %
  of the cell.

## 7. Artifacts (dev box, gitignored, `outputs/s246/bp/`)

* `kab.py`, `kab2.py BIN JOBS BUDGET WALLCAP LIST OUT KNOB VALUE` – the knob
  against itself under a budget; `kab2.py` appends the instrumented binary's
  channel calls, storing passes and cap hits. `kab4.py` adds `ARM_A` (the
  variable's value in the first arm) and `LIMIT_FLAG`
  (`--decision-limit`). `classify.py` – the storing cells with the store
  classification.
* `ufidl_all_x.tsv` (628 cells), `ufidl_wall_x.tsv` (the redo at 1,000
  conflicts), `ufidl_l35_x.tsv` (two at 1,000 decisions), `uflia_all_x.tsv`,
  `vhard.tsv`, `ufidl.tsv` (the first run, 124 cells at 20,000), and their
  logs; `classify.tsv`.
* `ab2000.tsv` and `bp_ab.py` – the twelve cells of the first look, both
  modes, pinned.
* `gates/` – `run_gate_{baseline,main}.log`, `smt_probe_ab.log`,
  `paired{,600}.log`, `verify.log`, `test.log`, `test-doc.log`;
  `diff/` – the differential.
* `../bin/nixie-bpdirect` (the candidate), `nixie-perf-bp` (symbols kept),
  `nixie-s6x` and `nixie-s6y` (the two instrumented binaries);
  `s6x-instrumentation.patch` (the first; the second adds the store
  classification, on the scratch branch `scratch/s6y`).
* `../cg/s260_*` – the before-profile's line listing (`cg/lines.py FILE
  SECTION TOP SHIFT` reads an `--auto=yes` annotation by `-- line N ---`
  header) and the after-profile.
