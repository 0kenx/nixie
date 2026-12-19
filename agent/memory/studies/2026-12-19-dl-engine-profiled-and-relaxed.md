# The difference engine, profiled: its instructions are rational arithmetic, and the integer relaxation takes a third of them

Measured 2026-12-19. `main` at `b7440f2e`; the candidate is this tree. It
continues
[`2026-12-19-dl-any-endpoint-whole-logic.md`](2026-12-19-dl-any-endpoint-whole-logic.md)
§6 and its handoff's first "next" (the engine's fixed costs on the default
path). The landing bar is [`spec/system/verification.md`](../../../spec/system/verification.md)
§1.4 and [`spec/system/measurement.md`](../../../spec/system/measurement.md)
§2: a solving-path change.

**What landed.** One function, `extend_distance`, in
`nixie-theories/src/diff_logic/bellman_ford.rs`: the relaxation of a distance
along an edge, `Ratio<i64> + Ratio<i64>`, takes an integer path when both
denominators are 1 – one addition, no reduction – and the general sum
otherwise. The same value, bit for bit. **Nothing moves** – the verdict and
every counter identical to `main` on 14 budgeted cells, on the project's
probe corpus (28 cells), on the CNF gate corpus (12 cells), and on 608
cells of three logics under a budget (§4) – and the instructions fall:

| | before → after | ratio |
|---|---|---:|
| QF_AUFLIA, knob on, `swap_t1_pp_sf_ai_00010_009` (500 conflicts) | 2.416 G → 1.333 G | **0.552** |
| QF_AUFLIA, knob on, `rep_sat_16` / store chain 16 | 7.83 → 5.23 G / 4.64 → 3.43 G | 0.668 / 0.739 |
| QF_UFIDL (the default path), `pete2/f7b`, `c6n`, `g6nidw`, `c7idw_s` (200 conflicts) | – | **0.744 / 0.804 / 0.883 / 0.904** |
| QF_UFIDL, `pete2/*` at 2,000 conflicts (the three cells added to `smt_probe_cells.txt`) | – | 0.731 / 0.742 / 0.936 |
| QF_UFIDL, `vlsat3_f01`, `vlsat3_f30`; QF_AUFLIA with the knob off | – | 1.000 |

The box ran at load 24–90 on 20 cores; every number below is a retired
instruction count pinned to one P-core, or a callgrind count, or a counter.
No wall is evidence.

## 1. Method: a profile without `perf record`

`perf record` is refused on this box (`perf_event_paranoid = 2`, no root):
every sampling event, software ones included. Counting is allowed, which is
what the pinned counts are. So the profile is **callgrind** (valgrind 3.26.0,
`nix shell nixpkgs#valgrind`): exact executed-instruction counts per function,
deterministic, attributed to inlined frames – on the `perf` profile build
(`--profile perf`: release codegen, symbols kept; release strips them). It
runs a cell 50–100× slower, so every profiled cell is a **budgeted prefix**
(`--conflict-limit`), the same prefix on both sides.

Two instruments, both on the raw call graph:

- **`--toggle-collect='F'`** collects only while inside `F`. The run's total
  *is* `F`'s inclusive cost, recursion-safe; its flat profile is the work
  beneath `F`. (`callgrind_annotate --inclusive` misbehaves on these files:
  uninitialised-value warnings, a truncated listing.)
- **A calibration against the hardware count.** Callgrind charges a `rep
  stosb` once **per byte**; the CPU retires it as one instruction. On the
  first profiled cell the callgrind total exceeded the native count by 534 M
  and `memset` alone showed 517 M: the same number. Everything `memset`-shaped
  in a callgrind profile is inflated that way, and is nearly free natively.
  Scalar code (arithmetic, branches, hash lookups) is not: with the `memset`
  removed the callgrind total is within 0.4 % of the hardware count.

Profiles and the toggle runs are `outputs/s246/cg/*.cgout` (gitignored);
`cgsum.py` reads them. Budgeted prefixes: `pete2/c7idw_s` at 200 conflicts
(5.46 G callgrind, 4.92 G native), `pp-invariant` knob on (0.98 G), the ×77
cell knob on at 500 conflicts.

## 2. What the profile says

**Inclusive, by toggle** (callgrind Ir, share of the run):

| cell | `diff_primary_check` (the engine) | `Simplex::propagate_bounds_in` | `resync_theory_state` |
|---|---:|---:|---:|
| `pete2/c7idw_s`, 200 conflicts, default path | **1.557 G / 28.5 %** | **2.854 G / 52.3 %** | 0.03 % |
| `pp-invariant`, knob on | 0.382 G / 38.9 % | – | – |
| ×77 cell, knob on, 500 conflicts | 2.177 G | – | – |

**Inside the engine** (the toggle's flat profile; callgrind Ir):

| | `pete2/c7idw_s` (1.557 G) | ×77 cell (2.177 G) |
|---|---:|---:|
| `Ratio<i64>` arithmetic: `reduce` (Stein's gcd, two divisions), `add`, `cmp` | **580 M (37 %)**, of which `reduce` 410 | **856 M (39 %)**, of which `reduce` 756 |
| `spfa_loop` and its queue/indexing | ~350 M (23 %) | ~520 M (24 %) |
| seeded checks, by line (`check_incremental_from`, 16,855 calls) | 301 M (19 %) | – |
| full checks, by line (`check`, 641 calls) | 68 M (4 %) | 26 M |
| **the cycle explanation's full check (83 calls)** | **433 M (28 %)** | – |
| `memset` (the callgrind artifact of §1) | 517 M | 1 M |

The line-level split is `callgrind_annotate --auto` on `solver.rs`: one
seeded check costs 17.9 K instructions, a full check 106 K, and **the full
check that explains a cycle 5.2 M – 83 of them are 28 % of the engine.** A
full SPFA on a graph that *holds* a negative cycle keeps relaxing until a
node's enqueue count passes n + 1: O(V·E) on a graph of 400–600 nodes.

**The relaxation.** `spfa_loop` is `du + edge.weight` then `new_dist < d`,
on `Ratio<i64>`. num-rational's `Add` with equal denominators builds
`Ratio::new(n₁ + n₂, d)` and reduces it: `reduce` special-cases 0 and 1, then
takes Stein's gcd (a data-dependent loop of shifts, trailing-zero counts and
subtractions), divides by it twice and checks the sign – about a hundred
instructions, of which `reduce` is 72, the `Ord` 14 and the `add` 16. On
`pete2/c7idw_s` that is **5,663,230 relaxations in all**, seeded and full runs
alike, for 16,855 seeded checks and 724 full ones.

## 3. The change, and why it is the same value

An integer graph has denominator 1 on every weight and every distance: the
initial distances are `from_integer(0)`, the weights `effective_bound`, the
sums of integers. For two such operands every branch of `reduce` returns
`(n₁ + n₂, 1)` – the zero case sets the denominator to 1, the one case
returns `(1, 1)`, `gcd(n, 1)` is 1 for every `n` including `i64::MIN` (which
Stein's gcd returns before its absolute value) – which is what
`Ratio::from_integer(n₁ + n₂)` builds, with no work. The sum is the same
expression `n₁ + n₂`, so the overflow behaviour is the same. A real graph
(`QF_RDL`) keeps the general sum; one fractional operand is enough to take
it. `Ord` already compares numerators when denominators are equal, so the
comparison was left alone.

Applied at the three `Add` sites: the SPFA loop (the hot one) and the two in
the Bellman-Ford `run`, so the two algorithms keep the same arithmetic. Not
applied to `effective_bound` (once per constraint, not per relaxation) nor to
the cycle weight's `+=`: `AddAssign` multiplies where `Add` takes the
equal-denominator branch – the same reduced value, a different intermediate
product – and there was no reason to move its overflow envelope.

**Tests** (`bellman_ford/tests.rs`, four): the integer sum against the general
one on both sides of every branch of `reduce` (0, 1, either sign, both
extremes; overflowing sums left out); the general sum on true fractions and on
one fractional operand; a two-hop distance pinned through the SPFA; and
**`a_reported_cycle_is_a_closed_negative_walk`**: 20,000 random graphs with
parallel and strict edges through the real `Spfa`, against an exact
Bellman–Ford oracle – a reported cycle is a closed walk of negative weight,
none is reported on a consistent graph, none is missed on an inconsistent one,
and the returned distances satisfy every constraint. With the fast path
mutated one off, the four fail, and two of the older tests with them.

## 4. Identity, and the instruments

* **Budgeted cells**, `main` (`nixie-head-e0d3db4f`) against the candidate,
  pinned to core 6, the two arms back to back (`abargs.py`): 14 cells, the
  verdict and every counter identical on each.
* **The project's probe corpus** (`smt_probe_ab.sh`, 25 cells, no
  `EXPECT_TRAJECTORY_SHIFT`): identical, instruction geomean 1.0001 – because
  **none of its cells had ever relaxed an edge in the sparse engine**:
  `vlsat3_f30` routes to QF_UFIDL but feeds it nothing, and the QF_AUFLIA
  cells run with the knob off. Three cells now join `smt_probe_cells.txt`
  (`pete2/c7idw_s`, `f7b`, `c6n`, 2,000 conflicts each): identical counters,
  ratios 0.936 / 0.731 / 0.742, geomean 0.798.
* **Three logics under a budget** (`ident.py`: the first 2,000 conflicts of
  every cell, 20,000 with the knob on; verdict and the whole `; stats:`
  line): QF_AUFLIA with the knob on, 337 cells – 334 identical, and 3 killed
  on one side by a `pkill` of mine, re-run identical; QF_UFIDL, 142 cells,
  identical; QF_IDL, 129 cells – 126 identical, and 3 whose `main` side had
  outrun the harness's 900 s limit or been killed, re-run identical at a
  500- or 2,000-conflict prefix. The passes stopped there: on this box
  `vlsat3_c87` needs 1,000 s for 500 conflicts under load. **No cell differs.**
* **The perf gate** (`run_gate.sh`): PASS against the pinned baseline
  (conflicts geomean 0.729, decisions 0.825, n = 9, three cells trivial – the
  earlier landings, none of them this one), and PASS against `main`'s binary
  with every cell at **1.000 / 1.000**. `paired_instructions.sh` against
  `main`: 12 CNF cells, conflicts identical, instruction geomean **1.0000**.
* **Suites**: `just verify` green on this tree (build, clippy, the
  extra-warnings check, fmt, doc, the ten gate scripts, the `no_std` check
  and smoke, three wasm cross-checks, member-check); `just test-doc` green.
  `just test`: 10,720 run, 10,717 passed, 3 timed out at nextest's 180 s
  under a load of 55–108 (`ff_f4_properties::f4_and_buchberger_bases_agree`,
  `bv_division_semantics::wide_widths_match_the_reference`,
  `arrangement_round_regressions::pete_5s_family_instance_is_unsat`); each
  passes alone on this tree, in 85–97 s at that load. Re-run at a load of 46:
  **10,720 run, 10,720 passed (8 slow), 21 skipped, rc 0.** `main` then took
  PR #245 (the TLA front end: no solver crate, no gate harness, no file of
  this change), and the commit was rebased onto it; the CLI built from the
  rebased tree has a `.text` byte-identical to the gated one, and the three
  suites ran again there: `just verify` green, `just test` **10,745 run,
  10,745 passed**, `just test-doc` green.
* **A differential at the candidate** (`bench/differential/bench_diff.py`,
  the pinned 270-cell sample with model validation, `main` first and the
  candidate against it): 190 solved, 190 agree with z3, **0 soundness
  disagreements**, 95 of 95 `sat` models valid, rc 0 against the baseline
  (`main`: 185 solved, 0 disagreements, 93 of 93 valid, one emit failed).
  Eight cells differ between the two runs, all from a timeout or a failed
  emission in the `main` run, which ran during the suite's peak load.

## 5. What the profile found and this change leaves

1. **The simplex's bound propagation is the larger half of the default
   path.** `Simplex::propagate_bounds_in` is 52 % inclusive on
   `pete2/c7idw_s`: in its flat profile about 31 % is pointer and slice
   indexing, 18 % hashbrown lookups (`raw.rs`, `bitmask.rs`, `tag.rs`), 6 %
   `NonZero` comparisons, 5 % `raw_vec`, 3.5 % `smallvec`. Its own `; stats
   s6:` line on that cell at 2,000 conflicts: **267,458 passes, as many
   scans, 0 rows skipped** – 133 full-tableau passes a conflict. The lookups
   are `int_vars.contains(..)` at three sites and `self.tableau.get(&var)`
   at one, per row and per variable; whether a variable is integer is a fact
   about the variable, so a dense marker would answer the same without a
   hash. A different subsystem from this one, with a campaign of its own
   behind it (the slice-6 comments); the next profile to take, as a
   solving-path change in its own right.
2. **The cycle explanation's full check**: 28 % of the engine on the same
   cell, 83 events at 5.2 M each, a fiftieth of a normal full check's cost
   times fifty. The seeded run that detects the cycle is cheap; the full run
   that explains it is not. Two ways out, both soundness-critical and neither
   taken here: explain from the seeded run's own parent forest (the code says
   that forest "cannot explain it" – it can whenever the seed itself was
   improved, which a cycle through the new edge always does), or bound the
   full run's work once a cycle is known to exist. Either moves which cycle
   is explained, so it is a heuristic landing, not an inert one.
3. **The queue and indexing mechanics of `spfa_loop`**: 23–24 %, small pieces.
4. **Not the scratch `Vec`s.** The previous study's §6 and its handoff put
   the three per-call `Vec`s of `seed_from` first. Natively they are three
   `rep stosb` and an allocate and a free each: with the allocator's own work
   (the `mimalloc` entries of the engine's profile) about 25 M of a 4.9 G
   run, 0.5 %. The 33 % they showed was callgrind's `rep stosb` accounting
   (§1).

## 6. A soundness note on the detector and its fallback

`extract_negative_cycle` returns the one trigger edge as the "cycle" when it
cannot close a parent loop, without weighing it; a lone difference constraint
is always satisfiable. That is harmless only while the detector never fires
without a negative cycle. Its test – a node enqueued more than n + 1 times –
is complete (a cycle always trips it); that it never fires on a consistent
graph is the assumption. A replica of `run` and `spfa_loop` searched for a
counter-example: 520,000 random graphs in five families (small and wide
weights, DAGs where any detection is false, layered diamonds, backward
chains), none found; the highest enqueue count any node reached on a
consistent graph was 9 with n ≤ 16, far from n + 1, and the fallback was never
taken. That is evidence, not a proof. The test of §3 keeps looking on every
run, on the real engine.

## 7. The knob

Unchanged: `NIXIE_DL_ANY_ENDPOINT` stays off. This takes the ×77 cell from
about ×77 of the off-arm's instructions to an estimated ×42 (the 500-conflict
prefix measures 0.552): the search on the unsatisfiable twins is still the
longer one, and the satisfiable cells are still × 1.6 in total.

## 8. Not done

- Walls on a quiet box, for this change as for the knob.
- No QF_RDL corpus on this machine, so the general (real) path is covered by
  the unit tests only; it is the path this change does not touch.
- The cycle explanation (§5.2) and the simplex's bound propagation (§5.1).

## 9. Artifacts (dev box, gitignored, `outputs/s246/`)

`cg/*.cgout` and `cgsum.py`; `abargs.py` (paired budgeted cells with extra
arguments, counters checked); `ident.py` (counter identity over a logic);
`spfa_fp_search.py` (the replica's search); `relax_{ufidl,auflia}{,_out}.tsv`,
`gate_*.log`, `verify.log`, `ident/*.tsv`; binaries `bin/nixie-relax2` (this
tree) and `bin/nixie-head-e0d3db4f` (`main`).
