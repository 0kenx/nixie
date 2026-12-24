# The seed knob reaches the SMT path: `NIXIE_SAT_SEED` is a row of the SAT core's table, every core takes it at its construction, and the record #261 asked for is produced

Measured 2026-12-23. `main` at `07cdd3c4` for the measurements of §4.1 and
§4.2; the tree was rebased twice at the landing, onto `a122ed04` and onto
`8cf49b48`, after seven TLA+ PRs and two version bumps (0.4.5, 0.4.6) and
no solver or CLI source. The candidate is this tree, measured against
`main` at each of the three. It answers #294: `spec/system/measurement.md` §2.2
names `NIXIE_SAT_SEED=<u64>` over ≥ 10 seeds as the replication for an
effect too small for the single-seed gate, and the SMT path ignored the
variable – the three read sites were the two DIMACS paths and `maxsat.rs`,
and the SMT solver's embedded core always started from the constant in
`solver/mod.rs` – so a ten-seed record of an SMT cell was ten copies of one
trajectory. With the variable unset this is not a solving-path change: the
row's default is `None`, and the search is `main`'s to the instruction
(§4.3).

**What landed.** `SatKnobs` gains the row (`rng_seed: Option<u64>`,
`NIXIE_SAT_SEED`, trimmed, unparseable is unset), `Solver::with_config`
takes it as the random stream's seed at construction, and so does every
front end that carries the table: the SMT path, which already carried it
into its embedded core and had no seed to carry; the DIMACS paths, whose
two hand reads are gone; `maxsat.rs`, which reads through the row. The
unified bit-vector engine takes it too, handed down by the orchestrator
(`BvConfig::sat_rng_seed`), the one switch of the environment's table it
takes (§1). The registry (`agent/memory/guides/environment.md`) lists the
variable for the first time.

**The verdict.** Inert by default: 28 probe cells, every verdict and counter
identical to `main`'s, instructions 1.0000; the perf gate 1.000 / 1.000
(§4.3). With the variable set, SMT cells move: ten seeds are ten
trajectories on each of the three cells #261 named, with a spread of 1.31
to 1.46 in decisions at 2,000 conflicts, where `main` gives one (§4.1). And
the first thing the fix made possible is the record #261's landing could not
produce: its solver at each seed against the pre-#261 trajectory is ×0.739
on `f7b` and ×0.782 on `c6n` (dearer on no seed) and ×1.046 on `c7idw_s`
(dearer on 7 of 10); thirty (cell, seed) pairs, ×0.8455 (§4.2).

## 1. The change

**The row** (`nixie-sat/src/knobs.rs`, a section of its own, "the random
stream"): `pub rng_seed: Option<u64> = "NIXIE_SAT_SEED", None,
|v| Some(knobs::parse_trim::<u64>(v));`. The default is `None`, which the
core reads as [``nixie_sat::DEFAULT_RNG_SEED``], the constant the
constructor used to write twice as a literal and now names once.

**The construction** (`nixie-sat/src/solver/mod.rs`): `with_config` captures
`config.knobs.rng_seed.unwrap_or(DEFAULT_RNG_SEED)` beside its other
construction-time captures and gives it to both `rng_seed` and `rng_state`,
exactly as `set_rng_seed` would after the fact. No other site reads the
variable in the library crates, and the three CLI sites that read it by hand
are gone or read the row.

**Why at construction and not `set_rng_seed` afterwards:** ADR 0028's rule
is that a construction from a typed configuration reads no environment and
two solvers in one process differ in any switch. A seed applied by the
front end after construction would need the front end to know, and the SMT
orchestrator builds its core inside `Solver::with_config`, where no front
end stands. Applied by the core, it is a property of the configuration, and
the SMT path needed one line (`sat_config.knobs = config.sat_knobs`, which
was already there).

**The bit-vector engine** (`nixie-theories/src/bv/solver.rs`,
`config.rs`): `BvSolver` embeds its own SAT engine for the lazy
bit-blasting path (`NIXIE_BV_UNIFIED=0`, and every goal the unified route
refuses), built from `embedded_sat_config()`, typed defaults throughout –
so a bit-vector cell on that path would have kept the default seed while
the core above it moved. `BvConfig` gains `sat_rng_seed: Option<u64>`;
`embedded_sat_config` builds the engine's table as `SatKnobs { rng_seed,
..default }` – the seed alone, because handing the whole table down would
change what every other `NIXIE_*` experiment does on that engine, which is
not this change's to do. The orchestrator passes
`config.sat_knobs.rng_seed`.

**The CLI** (`nixie-cli/src/processor.rs`, `maxsat.rs`): the two DIMACS
sites called `set_rng_seed` after `with_env_overrides()`; the table that
call fills now carries the seed, and the core applies it – the same value,
the same rule, one place less. `maxsat.rs` kept its typed `sat_seed` (the
`nixie-opt` engines are built from `Solver::new()` and take the seed
through `set_rng_seed`, which is theirs to keep) and fills it from the row
instead of a raw `std::env::var`.

**The registry:** `scripts/gen_environment_doc.py` reads the tables of the
library crates, and the CLI's raw reads were invisible to it – the variable
`measurement.md` §2.2 names was in no registry. The row puts it there
(180 variables, 189 read sites).

## 2. Three decisions

**The row keeps the DIMACS paths' meaning: the raw state.** Two setters
exist. `set_rng_seed` writes the value as the xorshift64 state itself – the
DIMACS paths' reading since their seed replication landed, and the one
behind every DIMACS seed record in the tree (`2026-11-14-dimacs-preset-study`,
2 presets × 10 fixed seeds). `set_random_seed` mixes it through one
splitmix64 round (`seed_to_rng_state`), and is the SMT-LIB `:random-seed`
option's. One variable with two meanings by path would be a third
convention; the row takes the raw one, so `NIXIE_SAT_SEED=7` is the same
trajectory on a DIMACS file as on an SMT cell, and every DIMACS seed
record still reproduces.

**`0` is documented, not remapped.** Raw `0` is xorshift64's fixed point:
every draw is zero, the stream never moves. `set_random_seed(0)` maps to
the default state; `set_rng_seed(0)` does not, and never has. Remapping it
would change one DIMACS trajectory (seed `0`'s) without a measurement, so
the row says what `0` is and the guide says seeds start at 1.

**The option beats the row.** `:random-seed` is set on an instance, after
the solver is built; the row's seed is the run's. The later one wins, as
before for every option, and `:random-seed 0` is the default stream there –
pinned by a test.

## 3. Tests

Five, one per place the seed now passes.

* `nixie-sat` `the_configurations_seed_is_the_trajectory_from_the_first_solve`
  (`solver/tests.rs`): the core's row, on the CLI's seed-replication CNF –
  the seed is taken at construction, two seeds are two trajectories, one
  seed is one, the default seed named is the unseeded run, the verdict
  every seed's.
* `nixie-sat` `knobs::tests::two_solvers_differ_in_a_switch_with_no_environment_change`
  carries the row beside the others.
* `nixie-theories` `the_embedded_engine_searches_the_configured_seed`: the
  bit-vector engine on a search it must work for (16-bit `x² = 1` with
  every root excluded: 99, 100 and 124 conflicts on the default seed and
  seeds 1 and 2), and its table the unseeded engine's with the seed alone
  changed.
* `nixie-solver` `tests/sat_seed_replication.rs`: two solvers in one
  process differ in the seed with no environment read, on a deterministic
  QF_LIA cell (160 variables, 640 ternary clauses over `(> x c)` and
  `(<= x c)`), and `:random-seed` applied over the configuration's;
  `solver::tests::the_configurations_seed_reaches_the_bit_vector_engine`
  pins the hand-off.
* `nixie-cli` `sat_seed_env_moves_an_smt_cells_trajectory_not_its_verdict`:
  the same cell through the binary under `NIXIE_SAT_SEED`, beside the
  DIMACS test that stands unchanged – the path the issue names.

Mutations, each undone after: the core ignoring the row (fails at the
construction pin), the SMT path dropping it in `from_env` (the CLI test
fails; the library tests set the typed field and rightly do not see it),
the bit-vector engine dropping it (fails at the table pin).

## 4. Measured

Pinned to one P-core, `perf stat -x, -e cpu_core/instructions/u`;
instructions are the evidence and walls are not, at a load of 65–150.

### 4.1 Before and after, the three cells of the issue

`QF_UFIDL/pete2/{c7idw_s,f7b,c6n}` at 2,000 conflicts, seeds 1 to 10,
decisions:

| cell | `main` (its solver, today): distinct trajectories, median (min–max) | this tree: distinct, median (min–max), max/min |
|---|---|---|
| `c7idw_s` | 1, 89,243 | 10, 92,576 (80,993–117,830), 1.455 |
| `f7b` | 1, 64,682 | 10, 69,924 (60,295–80,317), 1.332 |
| `c6n` | 1, 59,912 | 10, 60,787 (55,951–73,402), 1.312 |

The QF_LIA cell through the binary: 2,845 conflicts unseeded (`main`: the
same), 2,963 / 2,921 / 2,947 on seeds 1 / 2 / 3. A QF_BV `stp_samples` cell
on the unified route: 1,255 decisions unseeded (`main`: the same), 1,512 /
992 / 839.

### 4.2 The record #261 asked for, and what it says

#261's landing committed the seedless figure the single-seed gate gives –
`pete2` at 2,000 conflicts ×1.105 / 0.954 / 0.817, "c7idw_s's moved
trajectory the dearer one" – and could not replicate it. Now, at each seed
of #261's solver (this tree's binary; the seed row changes nothing but
which trajectory is searched), against the pre-#261 solver's one
trajectory (`nixie-main-2ad3f945`, which ignores the seed), pinned
instructions at 2,000 conflicts:

Per seed, #261's solver against that one trajectory (dearer in **bold**):
`c7idw_s` 0.978 **1.226** 0.954 **1.109** **1.039** **1.117** **1.031**
**1.067** **1.039** 0.928; `f7b` 0.777 0.710 0.713 0.699 0.834 0.723 0.608
0.749 0.863 0.745; `c6n` 0.847 0.745 0.886 0.764 0.829 0.717 0.811 0.796
0.731 0.715.

| cell | geomean over seeds | min–max | seeds dearer than pre-#261 |
|---|---|---|---|
| `c7idw_s` | 1.046 | 0.928–1.226 | 7 of 10 |
| `f7b` | 0.739 | 0.608–0.863 | 0 of 10 |
| `c6n` | 0.782 | 0.715–0.886 | 0 of 10 |
| 30 (cell, seed) pairs | **0.8455** | | |

Three things to read, with the unseeded trajectory in the same
measurement at ×1.101 / 0.954 / 0.817 (yesterday's ×1.105 / 0.954 / 0.817).
`f7b` and `c6n` gain on **every** seed, so #261's effect on them is not a
lucky trajectory; the unseeded one was in fact `f7b`'s dearest of the
eleven (0.954, against a median of 0.734). `c7idw_s` is dearer than
pre-#261 on seven seeds and dearer than its own unseeded trajectory on
three: the cost #261 reported on that cell is the cell's, not the seed's.
And the noise floor is wide – this tree's own instructions vary by ×1.24 to
×1.42 across seeds on these cells, `main`'s by ×1.000 to ×1.002 – which is
the whole argument for §2.2 of the spec: an effect of ±20 % is invisible to
a single-seed gate in either direction.

**Addendum, 2026-12-24.** The comparison above pairs nothing: the baseline
predates the seed row and has the one trajectory, so every seeded candidate
was held against a fixed point (§4.1's shape). Paired by seed against a
baseline with the row and without #261 – `main` with its merge reverted –
the three cells read 0.948 / 0.740 / 0.716 over the same ten seeds, thirty
pairs 0.795, and `c7idw_s` is cheaper on six seeds and dearer on four, not
dearer on seven: that was the baseline's default trajectory being cheap
against its own seeded ones. The default trajectory is the change's worst
of the eleven on all three cells. See
[`2026-12-24-the-paired-probes-under-ten-seeds.md`](2026-12-24-the-paired-probes-under-ten-seeds.md).

**The pairing this record lacks.** `spec/system/measurement.md` §4.2 makes
common-random-numbers pairing mandatory – the same seeds in both arms – and
on an SMT cell it was impossible before the row. The baseline here cannot be
seeded (it predates the row), so each figure sets one seeded trajectory
against one unseeded one: a distribution against a point, not pair against
pair. From
this landing on, any baseline built at or after it can be seeded, and the
paired form – the same seed in both arms, as `bench/maxsat/README.md`'s
`SEED=<u64>` has done for MaxSAT – is the one to use.

### 4.3 Inert by default

* `smt_probe_ab.sh` against `main`, both standing sets, three times: at
  `07cdd3c4` (28 cells, every verdict and counter identical, instructions
  geomean 1.0000, the narrowest 0.9993 and the widest 1.0001), against
  `main` at `a122ed04` (**28 cells, identical, 1.0000**) and against
  `main` at `8cf49b48`, the landing commit (**28 cells, identical,
  1.0001**).
* `run_gate.sh`: PASS against `main`'s binary at `07cdd3c4` (conflicts
  1.000, decisions 1.000, wall 0.98, n = 8), against the pinned baseline
  (0.701 / 0.806 / 0.79, n = 8 – #297 has landed since the 0.729 / 0.825
  it was last run against), against `main` at `a122ed04` (1.000 / 1.000 /
  0.91, n = 9) and at `8cf49b48` (1.000 / 1.000 / 0.92, n = 8).
* **Why the bytes, and not only the counters.** The release binary of the
  tree before the rebases is byte-identical to the one every measurement
  ran on (`.text` sha256 `7298d6e9…`, rebuilt after the last edit). Across
  a version bump it is not, and neither is `main`'s own: `main` at 0.4.4
  has a `.text` of 1,965,248 bytes and at 0.4.5 one of 1,965,568, and
  this tree's binary has `main`'s size at both – the row adds no byte, and
  the 320 are the bump's, under a whole-program LTO in which any input
  change moves code. The evidence at each landing commit is therefore the
  counters and the instruction counts of the probe runs above, not a
  hash.

## 5. Not done

* **`SatKnobs` cannot be built by literal outside its crate.** One field is
  of a type private to `nixie-sat` (`factor_sched: FreshSchedule`,
  `pub(crate)`), so `SatKnobs { rng_seed, ..Default::default() }` does not
  compile in another crate, and the lint-clean alternative it leaves – a
  field assigned after `Default` – is `clippy::field_reassign_with_default`.
  Two of this change's tests allow the lint and say why. A library user
  who wants one knob changed has no clean way to write it today; making the
  enum public is a one-word change and a public API decision, not this
  change's.
* **The lazy bit-vector path's counters are not the CLI's.** Under
  `NIXIE_BV_UNIFIED=0` the `--stats` lines read zero decisions and zero
  conflicts on cells the embedded engine decides: the CLI reports the
  CDCL(T) core's counters alone. The engine's seed is pinned at its own
  level (§3), not through the binary.
* **`0` stays the fixed point** (§2). A `set_rng_seed(0)` that maps to the
  default state would be a one-trajectory behaviour change on the DIMACS
  paths and wants its own measurement, or none.
* **`bench/differential` and the gates ran with the variable unset**; the
  seeded trajectories themselves are checked for verdict stability by the
  three tests and by z3 on the cells of §4.2 only at the default seed. A
  seeded differential – the same 270 cells under ten seeds – is the
  natural next use of the row, and not this change's gate.

## 6. Gates

* `just verify`: green on this tree – build, clippy with warnings denied,
  the dead-code check, fmt, doc, every gate script (the environment gate's
  registry check included), the `no_std` check and smoke, both wasm
  profiles, member-check – at `07cdd3c4`, after the rebase onto
  `a122ed04` (with `main`'s recursion ledger repaired beside this change,
  §7) and at the landing commit `8cf49b48` (the last after the repair
  was dropped: #301 had landed the same lines).
* `just test` was run once, in full, at `07cdd3c4` plus the change. The
  two rebases brought TLA+ code and two version bumps alone (no solver,
  theory or CLI source: `git diff a122ed04 8cf49b48 -- nixie-{base,core,
  math,sat,theories,solver,cli,opt}` is empty), and the TLA+ crates' own
  tests are their PRs' gates; it was not run again.
* `just test`: **10,895 run, 10,895 passed (10 slow), 21 skipped**, at a
  load of 40–52 – the five new tests among them, and the two wall-clock
  pins yesterday's load turned (`qlock-4-10-11.base`, Houdini) in it. A
  first run died at a load of 60 on `No space left on device` while the
  pool's slot linked the archive (the handoff's seventh item).
* `just test-doc`: green.
* `just fuzz-smoke`: not run – no parser or tactic changed; the core's
  construction gained one capture.
* `run_gate.sh`, `smt_probe_ab.sh`: §4.3.
* `bench_diff.py`, the 270-cell sample with model validation against z3:
at a load of 40–50 under a 60 s cap: this tree 199 solved, 199 agree,
  **0 disagreements**, 95 of 95 models valid (6 emissions failed at the
  cap) – the shape of #297's record for `main` (199 / 199 / 0, 91 of 91).
  The failures are the cap's; the same cells fail in both records. A first
  pass under the script's 10 s cap, at a load of 75: 178 solved, 178
  agree, 0 disagreements, 88 of 88 valid.
* `just emrep-check`: red on `main`'s tracked files with em dashes; none
  is this change's.

## 7. `main`'s recursion gate, repaired and dropped

After the first rebase `just verify` was red on `main`'s own code: the
recursion gate found ten recursions of #299–#302 unexcused and three
ledger lines stale, all in the TLA crates, and `main` at `a122ed04` failed
`just recursion-gate` on its own. Each was read before a line was written
(the TLC-format printer's `node` and `layout` check the budget with a
stand-in, `members`, `pairs` and `node`'s closures recurse under those
checks, `fold_name` was capped at 32 definitions); the ledger was repaired
as its own commit and the gate was green at 194 cycles, 0 follow-up, and
`just verify` green with it. Then #301 landed the same thirteen lines – and
did better by `fold_name`, giving it the budget check itself – before this
could land, and the repair was dropped on the second rebase. The second
day running that a TLA landing left the ledger behind; the rule stands:
fetch before patching a gate `main` fails.

## 8. Artifacts (dev box, gitignored, `outputs/s294/`)

`bin/nixie-seed` (the candidate, release); `seeds_pete2.tsv` (§4.1: cell,
arm, seed, verdict, conflicts, decisions); `seeds_instr.tsv` (§4.2: 30
paired instruction counts and the three pre-#261 ones); `probe.log`,
`gate.log` (against `main`), `gate2.log` (against the pinned baseline),
`bench_diff_seed/` (§6), `verify.log`, `test.log`, and the logs of every
test run and mutation (`t_*.log`).
