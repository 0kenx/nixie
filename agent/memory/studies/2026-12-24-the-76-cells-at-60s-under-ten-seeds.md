# The 76 cells at 60 s under ten seeds: 57 answers, none wrong, ten cells gained – and the other 66 are not waiting for a longer cap

Measured 2026-12-24, on `main` at `22ec8646` (nixie 0.4.9), with two
changes to `bench/differential/bench_diff.py` that this record lands with:
`--cells`, a file that selects cells from the pinned sample, and a model
check that gets the cap the verdict run got.

## 1. The question and the tool

The seeded differential of 2026-12-24
([`2026-12-24-the-seeded-differential-as-one-command.md`](2026-12-24-the-seeded-differential-as-one-command.md))
decided 194 of the sample's 270 cells under some arm and 76 under none, at
the 10 s cap. Those 76 had never had a seeded trajectory checked: at 10 s
every arm leaves them at the cap. The handoff's item was to run them at
60 s under ten seeds.

The harness had no way to name them, and its model check would have been
pointless there: `validate_model` ran under `min(timeout, 10)`, so at a 60 s
cap every cell that takes 30 s to decide would have come back "no model
emitted". `--cells <file>` keeps the sample's instances named in the file,
in sample order, and refuses a path outside the sample – the file selects
and cannot add, because the sample's z3 verdicts are what a verdict is held
against. The model run now gets the cap the verdict run got. The list is
committed as `bench/differential/sample/never_at_10s_2026-12-24.txt`, with
its provenance in the header: a snapshot of that run, on that box.

Twenty unit checks (four for `--cells`, one of which fails under the old
model cap), three mutations each caught. The run: eleven passes, ten cells
at a time, 58 minutes at load 25–60, model-validated (z3 4.16.0).

## 2. Result

| | |
|---|---:|
| (cell, pass) pairs | 836 |
| decided | **57** |
| decisive verdicts disagreeing with z3 | **0** |
| cells decided differently by two arms | **0** |
| `sat` answers / models valid / invalid | 26 / 24 / **0** |
| cells decided by at least one arm | **10 of 76** |
| – by nine or ten arms | 3 |
| – by one arm | 1 |
| never decided at 60 s | **66** |

Each pass decides 1 to 9 cells (the unseeded arm 9, seed 2 one, seed 10
eight) and agrees with z3 on every one. The seeds decide one cell the
unseeded arm leaves undecided; the unseeded arm alone decides one. Two `sat`
answers emitted no model (the model run crossed the cap); none was invalid.

**The ten gained**, with the arms that decided each: `QF_ANIA/…/diff/3`
(`unsat`, 9 arms, 32–55 s), `…/diff/4` (`sat`, 7, 27–60 s), `QF_BV
sage/app7/bench_4683` (`unsat`, 9, 28–61 s), `QF_IDL
qlock-4-10-32.induction` (`sat`, 5), `QF_IDL 20.6.schur.lp` (`unsat`, 3),
`QF_UF gensys_icl_sk004` (`unsat`, 7), `QF_UFIDL vhard7` (`unsat`, 3,
52–59 s), `QF_UFLIA hash_sat_05_12` (`sat`, 10), `xs_28_48` (`sat`, 3),
`xs_30_50` (`sat`, 1). `vhard7` is the cell the harness was built on: it
answered `unsat` under three seeds, as z3 says.

## 3. The 66 are not at the cap

Of the 66 cells no arm decided, over 726 runs:

| logic | cells | `unknown` (the solver's own stop) | `timeout` |
|---|---:|---:|---:|
| QF_NIA | 25 | **250** | 25 |
| QF_ANIA | 12 | 66 | 66 |
| QF_UFIDL | 12 | 0 | 132 |
| QF_UFLIA | 7 | 22 | 55 |
| QF_LIA | 4 | 0 | 44 |
| QF_AUFLIA | 3 | 0 | 33 |
| QF_IDL | 3 | 0 | 33 |
| all | 66 | 338 | 388 |

**Nearly half of the runs end in the solver's own `unknown`, not the cap's**
– and the median time to that `unknown` is **0.7 s**. On QF_NIA it is 250 to
25: the solver declines these cells at the door, and `(:reason-unknown
incomplete)` is what it says – the arithmetic is incomplete on them (bilinear
products over the integers, `Stroeder_15…` and the `VeryMax` termination
conditions among them). No cap reaches a cell that is declined in under a
second; a longer one would find the same 0 of 25. This is the completeness
gap the older tables show as "QF_NIA 1/30 for every build", and it is not
time.

The other half is at the cap: QF_UFIDL (132 timeouts, 0 `unknown`), QF_LIA,
QF_AUFLIA and QF_IDL run to 60 s on every arm. For those a longer cap, or a
cheaper search, is the question – and none is decided between 10 s and 60 s
on more than a handful of seeds, so the cap's neighbourhood is wide.

## 4. What it says, and what it does not

It says that the cells a 10 s run cannot reach are **sound at 60 s under
ten seeds where they are reached**: 57 decisive answers, none wrong, no cell
with two verdicts, no invalid model. With the 10 s run this closes the
sample's seeded soundness at both caps: every cell the solver decides in a
minute, under eleven trajectories, agrees with z3.

It does not say the 66 are sound, and for 25 of them (QF_NIA) no run of
this solver at any cap will say it: they are declined. Their soundness is
not a measurement question until the arithmetic can hold them.

## 5. Not done

- Why the NIA arithmetic declines: which fragment, and whether the
  interval/MBQI routes could take any of the 25. A study of its own.
- The 39 cap-bound cells (QF_UFIDL, QF_LIA, QF_AUFLIA, QF_IDL) beyond 60 s.
- `--cells` in the differential's README is the whole documentation; a
  `--cells` for the perf gate's SMT probe would need a different shape (it
  already takes cells files).

## 6. Artifacts (dev box, gitignored, `outputs/s406/`)

`bin/nixie-main-22ec8646`; `cap60/` (`seeds.json`, `seed_{none,1..10}/`);
`cap60.log`; `verify.log`, `test.log`, `testdoc.log`.
