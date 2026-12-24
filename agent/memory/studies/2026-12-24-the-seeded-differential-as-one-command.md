# The seeded differential is one command: eleven arms in twenty minutes, 1,995 decided, none wrong, and the verdicts reproduce across builds

Measured 2026-12-24, on `main` at `d0d17ecb` (nixie 0.4.9), with the option
this change adds to `bench/differential/bench_diff.py`. Yesterday's
[`2026-12-23-the-seeded-differential.md`](2026-12-23-the-seeded-differential.md)
ran the same sample under the same seeds by hand: a shell loop, eleven
labelled directories and a 54-line analyzer beside the harness. It is a flag
now, its cross-arm check is the script's exit code, and the flag is tested
against a solver whose verdict is a function of the seed.

## 1. What changed

`bench_diff.py --seeds 1-10` runs the sample once unseeded and once per
`NIXIE_SAT_SEED`, the row that seeds the SAT core's search. The variable is
set for the child and **removed for the unseeded arm**, so a value in the
shell cannot turn the reference arm into an eleventh seed. Each arm writes
the four files it always wrote under `seed_<arm>/`; `seeds.json` beside them
holds the cross-arm analysis; the exit code is 1 on a z3 disagreement in any
arm **or on a cell two arms decided differently**.

The cross-arm check is the one that needs no oracle. On the pinned sample it
is implied: all 270 cells carry a decisive z3 verdict (147 `sat`, 123
`unsat`), so a split is always a disagreement too. It earns its keep on a
sample with an open cell, and in a bare run that never calls z3 – and both
are exercised end to end in `test_bench_diff.py` against a script that
answers `unsat` unseeded and on even seeds, `sat` on odd ones.

**`--jobs` did nothing, and now runs cells concurrently.** It was parsed and
never read. At `--jobs 10` the eleven arms take about 20 minutes at load
50–80, against 3.5 h sequentially; the file clock puts each arm after the
first between 1 min 36 s and 1 min 55 s.
The model check runs under the arm's own seed (the model has to come from
the trajectory that answered); that is a parameter the function did not take
before, optional at the end, so `revalidate.py`'s positional call still works.

Sixteen unit checks, 3 s, no corpus and no z3: the seed list (ranges,
lists, duplicates; `0`, a backwards range, a non-number and anything past a
u64 refused), the arm's environment, the cross-arm analysis, `_summary`'s
compatibility with `revalidate.py`'s three-attribute stand-in, and both run
paths end to end – the split and its exit code, a split on an open cell,
agreeing seeds passing, the single arm's unchanged layout, a timeout that is
not a soundness failure, the baseline compared with the arm of its own seed,
and the model check's environment. Eleven mutations of the harness, one per
behaviour, are each caught: a split that needs three verdicts, a split that
does not fail the run, the shell's seed reaching the unseeded arm, the model
check unseeded, every arm unseeded, no completeness regression, `decisive`
counting undecided pairs, no disagreement listed, a cell never unsound, the
unseeded comparison empty.

## 2. Result at `d0d17ecb`

Ten cells at a time, 10 s cap, `--validate-models` (z3 4.16.0):

| | |
|---|---:|
| (cell, arm) pairs | 2,970 |
| decided | 1,995 |
| decisive verdicts disagreeing with z3 | **0** |
| cells decided differently by two arms | **0** |
| cells decided by at least one arm | 194 of 270 |
| – by all eleven arms | 165 |
| – by exactly one arm | 5 |
| never decided at the cap | 76 |
| `sat` answers / models valid / invalid | 995 / 986 / **0** |
| `sat` with no model emitted | 9 |
| per-arm solved | 173 to 188, agreeing with z3 on every one |

The cap, not the seed, is where the sample is decided. Of the 975 undecided
pairs, 662 are timeouts and 313 are the solver's own `unknown`. QF_NIA is
decided 5/30 and QF_UFIDL 17/30; QF_BV, QF_UF and QF_AUFLIA 27–29/30.

**The five lottery cells** – decided by one arm, at the cap on the other
ten:

| logic | cell | the arm that decided it | the other ten |
|---|---|---|---|
| QF_ANIA | `cs_dekker_true-unreach-call.i` | seed 6, `unsat`, 10.81 s | all timeout |
| QF_UFIDL | `c10b_i` | seed 3, `unsat`, 6.42 s | all timeout |
| QF_UFLIA | `hash_sat_08_03` | seed 3, `sat`, 7.15 s | all timeout |
| QF_UFLIA | `xs_40_50` | unseeded, `sat`, 7.95 s | all timeout |
| QF_ANIA | `floppy2_…_true-termination.i` | seed 4, `sat`, 5.39 s | 7 timeouts, 3 `unknown` |

A cell that one seed decides in 6 s and ten others do not decide in 10 is
the clearest statement of what a seed is worth at a cap: nothing about the
formula, everything about the draw. Eighty-eight decided runs (4%) lie
between 5 and 10 s, the cap's neighbourhood; a seed moves an arm's solved
count by up to 15 cells through that neighbourhood alone.

**The 9 `sat` with no model** are all `model-run timeout`: the second run,
under the same seed, crossed the cap that the first came in under
(`hash_sat_08_03` answered in 7.15 s and its model run did not finish in
10). It is contention, not the model layer – yesterday, sequential, 1,010 of
1,015 emitted.

**A one-second grace.** `run_one` gives a process `timeout + 1.0` s before
it kills it, and a verdict is a verdict whenever it is printed; ten answers
in this run arrived between 10.0 s and 10.98 s and count as decided. That is
the harness's behaviour since before this change and every recorded number
was taken with it; it is noted here because the eleven-arm run is the first
that made it visible.

## 3. Across two days and two builds

The same 2,970 pairs ran yesterday, sequentially, on the previous build
(0.4.6, `07cdd3c4` plus #305's change; no solver source between the two).

- **1,986 pairs were decided in both runs; the verdicts are identical on
  every one.** That is the premise of a seed – one seed, one trajectory –
  seen across a build, not assumed from the mechanism.
- 42 pairs decided yesterday were not today, and 9 the other way. Yesterday's
  median time on the 42 was 7.0 s: the cap's neighbourhood under ten-way
  contention. The per-cell time today over yesterday, on pairs decided in
  both, has median 1.02 and a 90th percentile of 2.95: most cells did not
  slow, a tail ran three times as long.
- **One pair was not the cap.** `bench_8480.smt2`, unseeded: `unsat` in 0.70 s
  yesterday, a timeout today – while its ten seeded arms decided it in
  0.28–1.36 s in both runs and the cells beside it in sample order ran at
  their normal speed, several faster. Run alone, unseeded, it answers
  `unsat` in 0.6 s on both builds, five times out of five. It was a stall of
  one process, most likely the read of a 3.3 MB input (the sample's median
  is 22 KB) on the disk that saturates; that is an inference from the shape,
  not an observation. The consequence for the gate is the same either way: a
  wall-clock cap measures the box as much as the solver, and the count at the
  cap is not the gate's word. The verdicts are.

## 4. What it says, and what it does not

It says that at the 10 s cap, under ten seeds and none, on the pinned
sample, **no trajectory the core follows answers wrongly** – 1,995 decisive
answers, 0 wrong, 0 invalid models – and that a seed's answer is the same
tomorrow.

It does not say the 76 never-decided cells are sound under a seed; their
trajectories were never run to a verdict at this cap. They are QF_NIA and
QF_UFIDL mostly, the two logics where the sample is weakest, and the 60 s
cap has not been run under seeds. It says nothing about logics the sample
does not hold, and nothing about a change to the search made after
`d0d17ecb`: that is what running the gate again is for.

## 5. Not done

- The 60 s cap under seeds (yesterday's "not done", unchanged).
- A `just` recipe; the README's command is the interface, as for every other
  directory under `bench/`.
- Trajectory identity by counters. Two runs that agree on a verdict agree on
  the answer, not necessarily on the path; the CLI's `--stats` counters would
  settle it, and print zero on the cells the lazy bit-vector engine decides
  (the handoff's item 3).
- The grace, `timeout + 1.0`: left as it is, since every recorded number was
  taken with it.

## 6. Artifacts (dev box, gitignored)

`outputs/s324/`: `bin/nixie-main-d0d17ecb`; `seeded/` with `seeds.json` and
`seed_{none,1..10}/`; `seeded.log` (the full report); `verify.log`,
`test.log`, `testdoc.log`. Yesterday's run stays in
`outputs/s294/seeded_diff/`. The fake solver and the scratch samples are
created by the tests in a temporary directory and are not kept.
