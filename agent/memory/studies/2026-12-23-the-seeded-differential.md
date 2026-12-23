# The seeded differential: the 270-cell sample under ten seeds, 2,028 decisive answers, none wrong – the first soundness gate a seeded trajectory has had

Measured 2026-12-23, on `main` at `ae8c207f`'s solver (the binary
`outputs/s294/bin/nixie-seed`, built at `07cdd3c4` plus #305's change;
no solver source between the two). It is the first use of what
[`2026-12-23-sat-seed-on-the-smt-path.md`](2026-12-23-sat-seed-on-the-smt-path.md)
landed: before #305 an SMT cell had one trajectory, and every differential
the tree has run checked that one. Ten seeds are ten trajectories per cell,
and none had ever been checked against z3.

## 1. Method

`bench/differential/bench_diff.py` on the checked-in 270-cell sample (nine
QF logics, 30 cells each), `--validate-models` (z3 4.16.0 evaluates every
emitted model against its assertions), the script's 10 s cap, six jobs,
once unseeded and once per seed 1 to 10 through `NIXIE_SAT_SEED` (the child
inherits it; `outputs/s294/seeded_diff/run.sh`). Per arm the script's own
summary; across arms, `cross.py`: for every cell, the set of its decisive
verdicts over the eleven arms.

**The property is stronger than agreement with z3 per run.** A cell whose
eleven trajectories produce both `sat` and `unsat` is wrong however z3
votes – one of the two answers is false – and a wrong answer that z3
happened to share would not show in a per-run comparison. The cross-seed
check needs no oracle for that half, and z3 supplies the other: a decisive
verdict is either unique across seeds and equal to z3's, or it is a bug.

The load was 33–110; walls are not evidence, and the cap only moves which
cells finish. Arms 4 and 5 were lost to the disk filling (their results
could not be written; the handoff's first item) and rerun whole.

## 2. Result

| arm | solved | agree | disagree | unknown at the cap | models valid / sat | invalid |
|---|---|---|---|---|---|---|
| unseeded | 187 | 187 | 0 | 83 | 93 / 94 | 0 |
| 1 | 184 | 184 | 0 | 86 | 93 / 93 | 0 |
| 2 | 181 | 181 | 0 | 89 | 90 / 91 | 0 |
| 3 | 184 | 184 | 0 | 86 | 91 / 92 | 0 |
| 4 | 181 | 181 | 0 | 89 | 90 / 90 | 0 |
| 5 | 185 | 185 | 0 | 85 | 91 / 91 | 0 |
| 6 | 183 | 183 | 0 | 87 | 89 / 90 | 0 |
| 7 | 188 | 188 | 0 | 82 | 95 / 95 | 0 |
| 8 | 185 | 185 | 0 | 85 | 93 / 94 | 0 |
| 9 | 185 | 185 | 0 | 85 | 92 / 92 | 0 |
| 10 | 185 | 185 | 0 | 85 | 93 / 93 | 0 |

* **2,028 decisive (cell, arm) answers, 0 disagreeing with z3; no cell
  carries two decisive verdicts across the eleven arms.** 1,013 `unsat`
  trusted, 1,010 `sat` models valid of 1,015 `sat` answers (5 emitted no
  model at the cap), 0 invalid. Every arm exited 0.
* 171 cells are decided by all eleven arms, 23 by some (8 by five or
  fewer), 76 by none. The seeds decide **7 cells the unseeded arm leaves at
  the cap and lose none**: 194 of 270 decided at least once against 187.
  The 8 hardest of the partly decided, with the arms that decide them:

| arms | cell | z3 |
|---|---|---|
| 1 | `QF_ANIA/…/floppy2_….cil.c_9` | sat |
| 1 | `QF_UFLIA/mathsat/Hash/hash_sat_05_12` | sat |
| 2 | `QF_ANIA/…/sum10_….i_12` | sat |
| 2 | `QF_UFIDL/pete2/c10b_i` | unsat |
| 3 | `QF_ANIA/UltimateAutomizer/cs_dekker_…` | unsat |
| 3 | `QF_IDL/queens_bench/super_queen/super_queen97-1` | sat |
| 4 | `QF_UFIDL/pete/cxs-bp` | unsat |
| 4 | `QF_UFLIA/mathsat/Hash/hash_sat_08_03` | sat |

* Coverage at 10 s, cells decided at least once: QF_BV 29 / 30, QF_UF
  29 / 30, QF_AUFLIA 27 / 30, QF_LIA 26 / 30, QF_IDL 25 / 30, QF_UFLIA
  20 / 30, QF_UFIDL 17 / 30, QF_ANIA 16 / 30, QF_NIA 5 / 30.

## 3. What it says, and what it does not

It says the seeded trajectories of 194 cells are sound on the sample: no
theory, preprocessing or search path that a seed can reach answered
wrongly in 2,028 tries. That is the gate the row was for, and it passed.

It does not say more than the sample and the cap allow. 76 cells were never
decided – QF_NIA and QF_UFIDL mostly, and the `floppy2` family of
QF_ANIA – so their seeded trajectories are unchecked; the 60 s cap of the
landing record would decide some of them, and did not run here. And the
sample is 270 cells of a corpus of tens of thousands: a gate, not a proof.

One note corrected on the way: `bench_diff.py`'s docstring said the
instances pinned in `known_unsound_regressions.rs` "will trip exit 1 on
every run", and the README that a non-zero exit on four of them "is
acceptable for merge". Five of the guards are in the sample, and no arm
tripped: `bench_679`, `ext_con_064_002_0512`, `storecomm_t3_np_sf_ni_00010_001`
and `xs_8_13` answer `unsat` on every arm, z3 agreeing, and `vhard7` times
out on every arm. The regressions they pin are fixed, the tests hold them
so, and the two notes are rewritten.

## 4. Not done

* The 60 s cap over the eleven arms (the landing record's cap), and the
  cells only it decides.
* `cross.py` is a script under `outputs/` (gitignored); the property it
  checks – one decisive verdict per cell across seeds – belongs in
  `bench/differential/` as an option of `bench_diff.py` (`--seeds 1-10`),
  so the next seeded gate is one command and its exit code carries the
  cross-seed check. Not written: it changes a gate script, and wants its
  own change with the README.
* The probe (`smt_probe_ab.sh`) still checks counter identity unseeded;
  with both arms seedable from #305 on, a seeded probe – the same seed in
  both arms, per `spec/system/measurement.md` §4.2 – is the measurement
  form to add.

## 5. Artifacts (dev box, gitignored, `outputs/s294/seeded_diff/`)

`run.sh`, `rerun.sh`, `status` (every arm's exit), `seed_<arm>/` (the
script's `results.jsonl`, `summary.json`, `families.json`, `unsound.json`
per arm), `seed_<arm>.log`, `cross.py` and its output `cross.txt`.
