# Handoff – the difference engine profiled with callgrind, and the integer relaxation landed

**Handoff** – 2026-12-19, on `main` @ `b7440f2e` plus this tree. It continues
[`2026-12-19-dl-any-endpoint-ab.md`](2026-12-19-dl-any-endpoint-ab.md) (its
first "next") and records
[`../studies/2026-12-19-dl-engine-profiled-and-relaxed.md`](../studies/2026-12-19-dl-engine-profiled-and-relaxed.md).
Rows worked: #147 (the engine's price, found and a third of it removed). Not
touched: #145, #148, #158, #235, the rest of #215. Issues opened:
#260–#264; the new evidence is attached to #147, #149, #152, #215 and #246.
Continued by
[`2026-12-20-bound-prop-direct.md`](2026-12-20-bound-prop-direct.md): its
first "next" landed as a default change.

## Read this first

Seven things cost the most to learn today.

1. **`perf record` is refused on this box; callgrind is not.** Every sampling
   event fails at `perf_event_paranoid = 2` without root (`-q` hides the
   error, and a `| head` hides the exit code: check both). Counting is
   allowed. `nix shell nixpkgs#valgrind` gives valgrind 3.26: exact,
   deterministic instruction counts per function, 50–100× slower, so profile
   a **budgeted prefix**. `--toggle-collect='F'` makes the run's total `F`'s
   inclusive cost. (`callgrind_annotate --inclusive` is broken on these
   files.)
2. **Calibrate a callgrind profile against the hardware count.** It charges a
   `rep stosb` once per byte; the CPU retires it once. On the first cell the
   excess over the native count (534 M) was the `memset` line (517 M).
   Everything memset-shaped in a callgrind profile is inflated; the scalar
   code is not.
3. **The previous handoff's first "next" had it backwards.** It put the
   three scratch `Vec`s of `seed_from` first and the rational arithmetic
   second. Measured: the `Vec`s are 0.5 % of a run; the arithmetic is 37–39 %
   of the engine. A guess about cost is not a measurement, mine included.
4. **Never `pkill -f` or `pgrep -f` on a loose pattern, and never kill a
   PID you have not just read in a listing.** In one day a loose pattern
   matched my own shell four times: thrice it killed the shell running it
   (exit 143) – the last time from a kill list built in that same shell,
   whose command line named the pattern – and once it killed another pass's
   children and left three false `DIFF` rows in a paired run. List first
   (`ps`, read it), then kill explicit PIDs in a separate command. And when
   one side of a pair shows `none`, suspect your own kill before the solver.
5. **A worktree has none of the gitignored roots.** `just test` needs
   `smt-lib` and `satcomp2024`, the perf gate needs `precompile` for its
   baseline; symlink them in (the corpora guide says so for the corpora).
6. **The standing probe corpus had no cell that relaxes an edge in the
   sparse engine.** `vlsat3_f30` routes to QF_UFIDL and feeds it nothing;
   the QF_AUFLIA cells run with the knob off. Three `pete2` cells now sit in
   `smt_probe_cells.txt`.
7. **The box is shared.** My own passes took the load to 91. Run the heavy
   gates one at a time; pause the evidence runs while they run.

## What landed

* **`nixie-theories/src/diff_logic/bellman_ford.rs`: `extend_distance`.** The
  relaxation's `Ratio<i64>` sum takes an integer path when both denominators
  are 1: one addition, no gcd, no divisions – the same value on every branch
  of `reduce`, the same overflow. Applied at the SPFA loop and the two
  Bellman-Ford sites. No search moves.
* **Four tests** in `bellman_ford/tests.rs`: the integer sum against the
  general one (both sides of every branch of `reduce`), the general sum on
  fractions, a two-hop distance, and `a_reported_cycle_is_a_closed_negative_walk`
  – 20,000 random graphs through the real `Spfa` against an exact oracle.
  With the fast path one off, the four fail and two older ones with them.
* **`bench/perf_gate/smt_probe_cells.txt`**: `pete2/c7idw_s`, `f7b`, `c6n`
  at 2,000 conflicts.
* En dashes in the previous study (the repository's rule; `emrep`).

## Measured (pinned retired instructions; counters identical on every cell)

| | before → after | ratio |
|---|---|---:|
| knob on, ×77 cell (500 conflicts) | 2.416 G → 1.333 G | 0.552 |
| knob on, `rep_sat_16` / store chain 16 | 7.83 → 5.23 G / 4.64 → 3.43 G | 0.668 / 0.739 |
| default path, `pete2/f7b`, `c6n`, `g6nidw`, `c7idw_s` (200 conflicts) | – | 0.744 / 0.804 / 0.883 / 0.904 |
| `pete2/*` at 2,000 conflicts (the new probe cells) | – | 0.731 / 0.742 / 0.936 |
| cells that never feed the engine (`vlsat3_*`, knob off) | – | 1.000 |

## Gates

* `just verify`: green on this tree (build, clippy, the extra-warnings
  check, fmt, doc, the ten gate scripts, the `no_std` check and smoke, three
  wasm cross-checks, member-check).
* `just test-doc`: green.
* `just test`: 10,720 run, 10,717 passed, 3 timed out at nextest's 180 s
  under a load of 55–108 that was not all mine; the three pass alone on this
  tree in 85–97 s at that load. Re-run at a load of 46: **10,720 run, 10,720
  passed (8 slow), 21 skipped, rc 0.**
* Rebased onto `856caaac` (PR #245, the TLA front end alone; the CLI's
  `.text` is byte-identical to the gated build), and the three suites again
  on that tree: `just verify` green, `just test` **10,745 run, 10,745
  passed**, `just test-doc` green.
* `run_gate.sh`: PASS against the pinned baseline (geomean 0.729 conflicts,
  0.825 decisions) and against `main`'s binary (every cell 1.000 / 1.000).
  `paired_instructions.sh` against `main`: 12 cells, geomean 1.0000.
  `smt_probe_ab.sh` against `main`: 25 cells identical, 1.0001; the three new
  cells identical, 0.936 / 0.731 / 0.742.
* `ident.py`, counter identity under a budget: 14 budgeted cells; QF_UFIDL,
  142 cells; QF_IDL, 129; QF_AUFLIA with the knob on, 337 – **no cell
  differs** once the rows my own limits and kills had falsified were re-run.
* `bench_diff.py`, the 270-cell sample with model validation, `main` first
  and this tree against it: 190 solved, 190 agree with z3, 0 disagreements,
  95 of 95 models valid, rc 0.

## Per row

**#147 – the price of the cheap cycle test.** A third of the engine's
instructions were `Ratio<i64>::reduce`: Stein's gcd and two divisions per
relaxation, for a gcd that is always 1 on an integer graph. Removed. What the
profile leaves, by inclusive share on `pete2/c7idw_s` (200 conflicts):

- **`Simplex::propagate_bounds_in`, 52 % of the run** – the larger half of
  the default path: in its flat profile 31 % pointer and slice indexing,
  18 % hashbrown lookups, 6 % `NonZero` comparisons. Not touched.
- **the cycle explanation's full check, 28 % of the engine**: 83 events at
  5.2 M instructions each, a fiftieth of a full check's cost times fifty – a
  full SPFA on a graph that holds a negative cycle runs to O(V·E). Not
  touched: explaining from the seeded run moves which cycle is explained, so
  it is a heuristic landing.
- `spfa_loop`'s queue and indexing, 23–24 %.
- **the scratch `Vec`s: 0.5 %.** Not worth a change.

**#246 / the knob.** Unchanged: off. The ×77 cell goes from about ×77 of the
off-arm to an estimated ×42.

**A soundness note** (the study's §6): `extract_negative_cycle` returns the
one trigger edge as the "cycle" when it cannot close a parent loop, without
weighing it. That is harmless only while the detector never fires on a
consistent graph. A replica searched 520,000 random graphs in five families
and found no such firing; the new test keeps looking, on the real engine.
Evidence, not a proof.

**#145, #148, #158, #235 – not touched.** Their entries in the previous
handoff stand.

## Corrections made during the day

The first read of the profile put `memset` at a third of the engine: the
`rep stosb` accounting of fact 2. The study's first draft carried a guessed
figure for the ×77 cell's `add` cost and a relaxation count that read as
seeded-only; both are corrected in it. Three `DIFF` rows in the knob-on
identity run and three in the QF_IDL run were my own (a `pkill`, a 900 s
limit of `ident.py` that a `vlsat3_c*` cell outruns, and a kill); re-run,
all six identical.

## Artifacts (dev box, gitignored, `outputs/s246/`)

* `cg/*.cgout`, `cgsum.py` – the callgrind profiles and their reader.
* `abargs.py A B CORE LIST OUT` – paired budgeted cells with extra arguments,
  counters checked; `ident.py A B JOBS BUDGET LIST OUT [KNOB=1]` – counter
  identity over a whole logic, resumable; `spfa_fp_search.py` – the replica's
  search for a false detection; `relax_{ufidl,auflia}{,_out}.tsv`,
  `probe_dl_cells.txt`, `ident/*.tsv`, `gate_*.log`, `verify.log`.
* Binaries `bin/nixie-relax2` (this tree, release), `bin/nixie-head-e0d3db4f`
  (`main`), `bin/nixie-perf` (the symbolised profile build; 268 MB – delete
  when done). Target dir `/media/data/proj/nixie-target-246`.

## Next, in order

1. **Done 2026-12-20** – not as a profile of the pass but as its removal
   from the assertion-time path: the passes were the atom-forcing channel's,
   one per call, and none ever stored, so `NIXIE_BOUND_PROP` defaults to
   `Direct` ([`2026-12-20-bound-prop-direct.md`](2026-12-20-bound-prop-direct.md)).
   What the item said:
   **Profile `Simplex::propagate_bounds_in` the same way** (toggle on it,
   callgrind, a `pete2` prefix): 52 % inclusive on the default path, 18 % of
   it hashbrown lookups inside the propagation loop – `int_vars.contains(..)`
   at three sites and `self.tableau.get(&var)` at one, per row and per
   variable – and 267,458 passes with as many scans and none skipped for
   2,000 conflicts on `pete2/c7idw_s`. A dense integer-variable marker would
   be the same answer without a hash. It is the simplex, and every
   arithmetic check runs it, so it is a solving-path change with everything
   that entails; #148's history (`set_lower_value` not monotone) says read
   the row path's discipline first. **#260.**
2. **Done 2026-12-22** – from the seeded run's own forest, every walk
   weighed, the fallback complete –
   [`2026-12-22-dl-cycle-from-the-seeded-forest.md`](2026-12-22-dl-cycle-from-the-seeded-forest.md).
   What the item said: **The cycle explanation**: explain from the seeded
   run's parent forest, or bound the full run once a cycle is known.
   Soundness-critical; the new property test is the net to build it under.
   **#261.**
3. **Finish the evidence of this landing if it is unfinished below**: the
   identity passes over QF_UFIDL and QF_IDL (resumable; `ident.py` skips what
   its file already holds), and walls on a quiet box.
4. **#262**, inert: a full check after every backtrack, and the queue
   mechanics.
5. **#264**: the `vlsat3_c87` trillions before the tenth conflict – 11 M a
   propagation before any theory – and a budget of one that does not end
   there.
6. The previous handoff's items 2–5: the resync's vocabulary (#263),
   propagation on the general path (the 2026-12-20 comment on #147), the
   knob's walls (#246), #148's design question, #158's lemma count, #235.
