# Handoff – the seed knob reaches the SMT path: `NIXIE_SAT_SEED` is a row of the SAT core's table and every core takes it at its construction

**Handoff** – 2026-12-23, on `main` @ `07cdd3c4` plus this tree, rebased
twice at the landing, onto `a122ed04` and `8cf49b48` (seven TLA+ PRs and
two version bumps; no solver or CLI source between). It
continues
[`2026-12-22-dl-cycle-from-the-seeded-forest.md`](2026-12-22-dl-cycle-from-the-seeded-forest.md)
(its first "next") and records
[`../studies/2026-12-23-sat-seed-on-the-smt-path.md`](../studies/2026-12-23-sat-seed-on-the-smt-path.md).
Rows worked: #294 (done). Not touched: #145, #147, #148, #150, #152, #158,
#235, #246, #262–#264, the rest of #215. Issues opened: none.

## Read this first

Eight things cost the most to learn today.

1. **The variable had two meanings already, and the row had to keep one.**
   `set_rng_seed` writes the value as the xorshift64 state itself – the
   DIMACS paths' reading, behind every DIMACS seed record in the tree –
   and `set_random_seed` mixes it through splitmix64, which is the SMT-LIB
   `:random-seed` option's. The row takes the raw one, so
   `NIXIE_SAT_SEED=7` is one trajectory on a DIMACS file and an SMT cell,
   and `:random-seed 7` is another. A third convention by path would have
   undone "one row is one rule".
2. **`0` is xorshift64's fixed point.** Raw `0` is a stream that never
   moves; `set_random_seed(0)` maps to the default state and
   `set_rng_seed(0)` never has. Documented, not remapped: remapping would
   change one DIMACS trajectory with no measurement behind it. The guide
   says seeds start at 1.
3. **The SMT path has a second search core.** `BvSolver` embeds its own
   SAT engine for the lazy bit-blasting path, built from typed defaults:
   handing the table to the CDCL(T) core alone would have left every
   bit-vector cell on that path at one seed. It takes the seed and nothing
   else of the environment's table (`BvConfig::sat_rng_seed`). And the
   CLI's `--stats` cannot see it: under `NIXIE_BV_UNIFIED=0` it prints the
   CDCL(T) core's zeros on cells that engine decides – so that engine's
   seed is pinned at its own level.
4. **`SatKnobs` cannot be built by literal outside `nixie-sat`.** A public
   field (`factor_sched`) has a type private to the crate, so
   `SatKnobs { rng_seed, ..Default::default() }` is E0603 elsewhere, and
   the alternative – a field assigned after `Default` – is
   `clippy::field_reassign_with_default` under `-D warnings`. Two of the new
   tests allow the lint and say why. A library user who wants one knob
   changed has no clean way to write it; the one-word fix (`FreshSchedule`
   public) is an API decision left for its own change.
5. **`nixie-solver` links every integration test into one binary**
   (`autotests = false`, `tests/main.rs`): a new `tests/*.rs` file is not
   picked up by itself, `every_test_file_is_registered` fails until it is
   registered, and its tests are named `file_stem::test`. An hour was lost
   to a filter that matched nothing.
6. **A seeded A/B needs both arms to take the seed.** The record #261
   asked for is now possible, and today's baseline (pre-#261) ignores the
   variable, so each figure is one seeded trajectory against one unseeded
   one – a distribution against a point, which §4.2 of the spec does not
   call pairing. From this landing on, a baseline built at or after it can
   be seeded, and the paired form is the one to use.
7. **The disk is shared and was full at 05:40.** `/media/data` hit 100 %
   with the suite's archive linking in the pool's slot directory: a
   handoff written at that moment came out as zero bytes, and the suite
   died on `No space left`. Nothing in the pool was collectable (every
   entry protected by a live root, nothing past the 24 h age); what was
   mine was this checkout's `target` (12 GB, incremental test objects
   mostly), and freeing it and the `doc` gate's output gave the suite its
   space back. Check `df` before a write that matters, and rewrite a file
   written at 100 %.
8. **Two scripts lost a pass to parsing.** `perf stat -x,` prints the
   count first and the event third (`awk -F, '$3=="cpu_core/instructions/u"
   {print $1}'`); a `/` unescaped in an awk regex, and a `-F,` handed to
   `perf` instead of awk, each cost a full 60-run sweep. And the release
   build's copy needs its directory: the script's `cp` failed on a missing
   `bin/` and the artifact was copied by hand before the pool's slot moved.

## What landed

`SatKnobs` gains the row `rng_seed: Option<u64>` (`NIXIE_SAT_SEED`,
trimmed; unparseable is unset), and `Solver::with_config` takes it as the
random stream's seed at construction (`nixie-sat::DEFAULT_RNG_SEED` names
the default once). Every front end that carries the table into a core now
carries the seed: the SMT path unchanged (it already carried the table),
the two DIMACS paths' hand reads gone, `maxsat.rs` reading through the row.
The bit-vector engine takes it by `BvConfig::sat_rng_seed`. The registry
lists the variable for the first time. Five tests, one per place the seed
passes; three mutations fail them. Study §1, §3.

Unseeded, the search is `main`'s: 28 probe cells identical to the counter,
instructions 1.0000; `run_gate.sh` 1.000 / 1.000 against `main`'s binary
and 0.701 / 0.806 against the pinned one. Seeded, ten seeds are ten
trajectories on each of the three cells of #261 (decisions spread ×1.31 to
×1.46), where `main` gives one. And the record: #261's solver at each seed
against the pre-#261 trajectory is ×0.739 on `f7b` and ×0.782 on `c6n`
(dearer on no seed) and ×1.046 on `c7idw_s` (dearer on 7 of 10); thirty
pairs ×0.8455. Study §4.

## Gates

* `just verify`: green on this tree at `07cdd3c4`, after each rebase
  (`a122ed04` with `main`'s ledger repaired beside it; `8cf49b48` as it
  stands), the environment gate's registry check included.
* Against `main` at `8cf49b48`, the landing commit: `smt_probe_ab.sh`
  28 cells identical, 1.0001; `run_gate.sh` PASS 1.000 / 1.000. (Against
  `a122ed04`: 28 cells identical, 1.0000; PASS 1.000 / 1.000.) Across a
  version bump the release binary is not byte-identical to the measured
  one, and neither is `main`'s own (320 bytes of `.text` under
  whole-program LTO; this tree's has `main`'s size at both versions) – the
  counters are the evidence at each landing commit.
* `just test` ran in full once, at `07cdd3c4` plus the change; the two
  rebases brought TLA+ code and version bumps alone.
* `just test`: **10,895 run, 10,895 passed (10 slow), 21 skipped**,
  at a load of 40–52.
* `just test-doc`: green.
* `just fuzz-smoke`: not run – no parser or tactic changed.
* `run_gate.sh`: PASS against `main`'s binary (1.000 / 1.000 / 0.98, n = 8)
  and against the pinned baseline (0.701 / 0.806 / 0.79, n = 8).
* `smt_probe_ab.sh` against `main`'s solver: 28 cells, every verdict and
  counter identical, instructions 1.0000.
* `bench_diff.py`, the 270-cell sample with model validation:
  under a 60 s cap, 199 solved, 199 agree with z3, **0 disagreements**,
  95 of 95 models valid (6 emissions failed at the cap).

## Per row

**#294 – done.** The knob is a row, every core takes it, the DIMACS rule
is unchanged, the default is inert.

**#261 – a measurement, not a reopen.** Its cells over ten seeds: the gain
on `f7b` and `c6n` is every seed's; the cost on `c7idw_s` is the cell's
(×1.046 over seeds, ×1.101 unseeded, dearer than pre-#261 on 7 of 10).
The landing message's figures stand.

**#145, #147, #148, #150, #152, #158, #235, #246, #262–#264, the rest of
#215** – not touched.

## Corrections made during the day

* **`main` could not verify again – repaired, then the repair dropped.**
  After the first rebase the recursion gate was red on `main`'s own TLA
  code (ten recursions of #299–#302 unexcused, three lines stale). Each
  was read before a line was written; the ledger was repaired as its own
  commit, the gate green at 194 cycles and 0 follow-up, `just verify`
  green with it. Then #301 landed the same thirteen lines – and gave
  `fold_name` the budget check itself, better than my `capped` line –
  before this could land, and the repair was dropped on the second
  rebase. Two days running a TLA landing left the ledger behind: fetch
  before patching a gate `main` fails, and check open PRs for the fix.
* The study's and the message's first version said the pre-rebase binary
  was "byte-identical" to the measured one across the rebase; across a
  version bump it is not, and neither is `main`'s own. The study says what
  is (§4.3).
* `git rebase -i --autosquash` without `GIT_SEQUENCE_EDITOR=true` waits on
  an editor for ever; the rebase had to be aborted and redone.

## Artifacts (dev box, gitignored, `outputs/s294/`)

`bin/nixie-seed` (release); `seeds_pete2.tsv` (decisions by cell, arm,
seed); `seeds_instr.tsv` (30 paired instruction counts and the three
pre-#261 ones); `probe.log`, `gate.log`, `gate2.log`, `bench_diff_seed/`,
`verify.log`, `test.log`, `t_*.log` (every test run and mutation). The
scratch space `/tmp/s294/` holds the QF_LIA cell of the study.

## Next, in order

1. **A seeded differential** – `bench/differential`'s 270 cells under ten
   seeds, z3 each – the first use of the row and the gate a seeded
   trajectory has never had (today's tests pin the verdict on three cells;
   the differential ran unseeded).
2. **`SatKnobs` literal outside its crate**: make `FreshSchedule` public or
   give the table a builder; then drop the two `allow`s.
3. **The CLI's `--stats` on the lazy bit-vector path** reports the
   CDCL(T) core alone; a cell decided by the embedded engine shows zero
   decisions. Either report the engine's counters or say so.
4. **`c7idw_s` under #261** is dearer on most seeds: which cycle the
   engine explains moves the search, and a choice that prefers the cycle
   through the fewest learned literals may be cheaper – a study, with the
   paired seeds now available.
5. **`set_rng_seed(0)`**: map it to the default state as
   `set_random_seed(0)` does, with a measurement of seed `0`'s DIMACS
   trajectory, or leave it documented.
