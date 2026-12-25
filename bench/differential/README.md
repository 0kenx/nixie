# Differential SMT bench (soundness + perf vs z3)

This is the harness that found the `vhard7` soundness regression that 9,858
passing unit tests did not. It runs an nixie
binary over a **pinned** SMT-LIB sample and diffs every verdict against z3, so
two builds / two PRs are compared over exactly the same instances.

**The `smt-lib/` corpus is not in git** (`.gitignore`d – it is ~100k external
benchmark files). Fetch SMT-LIB under `smt-lib/` before running – the one
page that says how is `agent/memory/guides/corpora.md`; the harness fails fast with
instructions if it is absent.

## The pinned sample

`sample/selected.json` – 270 instances, ≤30 per QF_* logic, sampled with
`SEED=20260807` from the z3-solvable (≤5 s) subset of `smt-lib/`. z3's verdict
and time are embedded, so a normal run does **not** invoke z3; only the nixie
binary under test is run. Checked in so every run is reproducible and directly
comparable.

## Generators (no corpus needed)

`mixed_fuzz.py` – generates random mixed Int/Real arithmetic (div/mod,
strict ineqs, boundary constants) and diffs every decisive verdict
against z3. `quant_fuzz.py` – generates random *quantified* goals over
uninterpreted sorts (definitional equalities, witness axioms,
tautological antecedents) targeting the MBQI surface; found the
blocking-clause false-`unsat` within 120 cases of its first run
(agent/memory/studies/2026-09-14-uflra-handoff-executed.md). Both take
`[path-to-nixie] [N] [SEED]` and need only z3 on PATH.

`set_venn_fuzz.py` – small quantifier-free finite-set formulas (three set
variables, `{}`, union / intersection / difference, `=` and `set.subset`
in both polarities, optionally two elements) against a brute-force oracle
over Venn regions, so it needs no reference solver. Its first run found
two relations the set reduction left unstated: a pair with no element to
state it at (issue #194) and a subset written the other way round from
its pair (agent/memory/studies/2026-12-08-set-relation-escapes.md). Takes
`[path-to-nixie] [N] [free|elems] [out-dir]`; a decisive verdict that
differs from the oracle's exits 1.

## Run

```bash
# from the repo root: build the solver under test, then bench it
cargo build --release -p nixie-cli
python3 bench/differential/bench_diff.py --bin target/release/nixie --label integrate
```

Flags:
- `--validate-models` – for every `sat`, re-run the solver to emit a model and
  ask **z3** whether `asserts ∧ model` is consistent (`unsat` ⇒ the model
  contradicts the assertions ⇒ the `sat` is not trustworthy). Needs z3 on PATH
  (`--z3`, default `z3`). Off by default; the bare gate never calls z3.
- `--baseline <summary.json>` – compare this run to a committed baseline and
  exit `2` on regression (`agree_z3` down, or `disagree_soundness` up).
- `--logic QF_ANIA,QF_BV` / `--limit N` – slice the sample (fast iteration).
- `--cells <file>` – the sample's cells named in the file, one path per line
  (`#` comments), in sample order. The file selects and cannot add: a path
  outside the pinned sample is refused, because the sample's z3 verdicts are
  what a verdict is held against. `sample/never_at_10s_2026-12-24.txt` is the
  76 cells no arm decided at the 10 s cap on 2026-12-24, for running them at
  a longer one. The model check gets the cap the verdict run got, so a cell
  that takes 40 s to decide can still have its model validated.
- `--seeds 1-10` – **the seeded differential**: the sample once unseeded, then
  once per `NIXIE_SAT_SEED`, the row that seeds the SAT core's search. The
  variable is set for the child and removed for the unseeded arm, so a value in
  your shell is overridden. Accepts ranges and lists (`1-10`, `1,2,5`); `0` is
  refused (xorshift64's fixed point). See *As a PR gate*.
- `--jobs N` – cells at a time within an arm (default `1`: sequential). The
  flag existed and did nothing until 2026-12-24. Verdicts do not depend on it;
  per-cell times do, so compare times only between runs at the same `--jobs`
  on a similarly loaded box. A cell near the cap can fall on either side.
- `--timeout`, `--out`, `--label`, `--extra` – as before.

Outputs land in `bench/differential/results/<label>/`:

- `results.jsonl` – per instance: path, logic, family, z3 verdict, nixie verdict, time, seed, and (with `--validate-models`) `model_status`.
- `unsound.json` – every instance where nixie disagrees with z3 on a sat/unsat.
- `families.json` – per-family rollup (disagreements, sat model-status counts); the family-neighbour view.
- `summary.json` – solved / agree_z3 / disagree_soundness / timeout / PAR-2, the arm's `seed` (null: unseeded), plus (with `--validate-models`) the **trust breakdown** below.
- `seeds.json` – (with `--seeds`; the four files above once per arm under
  `seed_<arm>/`, the unseeded arm's being `seed_none/`) the cross-arm analysis:
  every (cell, arm) pair, the decisive ones, those that disagree with z3, the
  cells two arms decided differently, the cells no arm decides, the cells by
  the number of arms that decide them, the model counts, and the cells the
  unseeded arm leaves undecided that a seed decides, and the reverse.

The script exits **non-zero on any soundness disagreement** (nixie `sat` where z3
`unsat`, or vice-versa). Timeouts / `unknown` are not soundness failures and do
not fail the gate. A **crash** does: a cell on which the solver exited any way
but 0 and the cap's is `crash` in `results.jsonl` (with its exit code), is
counted as `crash` in `summary.json` and printed as `*CRASH*`, and fails the
run with exit 1 in any arm, whatever it printed before it stopped. (Until
2026-12-25 a crash was filed as `unknown` and sat among the undecided:
`agent/memory/studies/2026-12-25-near-limit-constants.md`.) With `--seeds`, a
disagreement in any arm fails it, and so
does **a cell two arms decided differently** – a wrong verdict that needs no
oracle. (On the pinned sample every cell has a decisive z3 verdict, so a split
is a disagreement there too; the check is for a sample with an open cell, and
for a run without z3.) With `--baseline`, it also exits `2` on a completeness
regression – against the arm of the baseline's own seed – and on a crash the
baseline did not have (a baseline without the count predates it and reads as
0).

The harness has unit checks that need neither the corpus nor z3 – the seed
list, an arm's environment, the cross-arm analysis, and both run paths against
a solver script whose verdict is a function of the seed:

```bash
python3 -m unittest discover -s bench/differential -p 'test_*.py'
```

## Trust model (what `--validate-models` adds)

z3's embedded verdict is the satisfiability oracle: an nixie `sat` that agrees
with z3 *is* a correct answer (the instance genuinely is satisfiable), so
`agree_z3` remains the **completeness** count. But "correct" and
"trustworthy-as-evidence-to-port" differ, so `--validate-models` reports:

- `sat_model_valid` – nixie `sat`, z3 `sat`, and oziz's model is consistent with the assertions (real solve).
- `sat_model_invalid` – nixie `sat` whose model contradicts the assertions (bogus `sat` **or** a broken model emitter – either way not trustworthy).
- `sat_family_suspect` – an agreeing `sat` in a family that contains *any*
  disagreement (verdict or invalid-model) for this solver. The QF_ANIA pattern:
  one over-eager-sat mechanism scores on the satisfiable half and errs on the
  unsatisfiable half; the family flag says "don't credit this as a capability."
- `sat_trusted` – agreeing `sat` AND `model_valid` AND not `family_suspect`.
- `unsat_trusted` – an agreeing `unsat` (an over-eager-sat mechanism can never
  produce a correct `unsat`, so an agreeing `unsat` is trusted by construction).
- `trusted_total` = `sat_trusted + unsat_trusted` – **the number to plan ports
  against.**

The validator is **z3-based, not oziz's own** `--validate-model`/`eval_in_model`:
oziz's internal evaluator was measured to false-alarm on genuinely-satisfiable
UF instances, so it cannot be the oracle. Function models are skipped during
pinning – this can only make the check *lenient* (more `sat`), never a false
`unsat`, because `(asserts ∧ pinned-constants)` unsat already implies no
function extension rescues the formula.

**Two oracle limits to read the numbers with** (full detail in
`VALIDATED_RESCORE.md`): (1) `sat_model_invalid` is a **lower bound** – leniency
on partial/function models means a wrong model whose only error is in a skipped
function value passes as `valid`; (2) nixie's *internal* model-verification gate
(`model_refutes_assertions`) shares `arith.value` with `build_model`, so where
a wrong model surfaces as a numeric-equality collision the gate returns
`Undetermined` by construction – **a clean internal gate is not evidence of
model correctness in the theory-combination case.** Neither limit lets a
`sat_model_valid` row be read as a correctness proof.

## As a PR gate

For any PR touching the solver core (`nixie-solver`, `nixie-theories`,
`nixie-sat`, `nixie-nlsat`), run the gate on the pinned sample:

```bash
cargo build --release -p nixie-cli && \
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label pr
```

A non-zero exit means the PR introduced or kept a wrong-verdict instance and
must not merge until that instance is either fixed or added as a documented
`#[ignore]`d guard in `nixie-solver/tests/known_unsound_regressions.rs`.

For a PR that touches **how the search chooses** – phase saving, activity
bumps, restarts, anything that draws from the core's generator – and for a
periodic check, the gate is the seeded differential: an SMT cell has one
trajectory per `NIXIE_SAT_SEED`, and the unseeded run checks one of them.

```bash
cargo build --release -p nixie-cli && \
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label seeds \
      --seeds 1-10 --validate-models --jobs 10
```

Eleven arms over the sample in about 20 minutes at `--jobs 10` on a box at
load 50–80 (3.5 h sequential). Measured 2026-12-24 at `d0d17ecb` (nixie
0.4.9), ten cells at a time, 10 s cap: **2,970 (cell, arm) pairs, 1,995
decided, 0 disagreeing with z3, no cell decided differently by two arms;
986 models valid, 0 invalid, 9 `sat` with no model emitted** (995 `sat`
answers). Each arm decides 173–188 cells and agrees with z3 on every one; the
union decides 194 of 270 (165 by all eleven arms, 5 by one), and 76 are never
decided at the cap – QF_NIA 5/30 and QF_UFIDL 17/30. The seeds decide 9 cells
the unseeded arm leaves undecided; the unseeded arm alone decides 1 – and that
one is the caveat of a wall-clock cap: `bench_8480.smt2` answers `unsat` in
0.6 s on both builds whenever it is run alone, and stalled past 10 s once in
eleven arms, on a box whose disk saturates (its input is 3.3 MB; the sample's
median is 22 KB). The gate's word is in the verdicts it decides; a count at
the cap measures the box as much as the solver. Against the same seeds run
sequentially the day before on the previous build: 1,986 pairs decided in
both runs, verdicts identical on every one.

## Regenerating the sample

Only when the corpus or the sampling changes (not per-PR). Requires `z3`:

```bash
# 1. list every .smt2 under smt-lib/
find smt-lib -name '*.smt2' > bench/differential/sample/all_smt2.txt
# 2. screen with z3 (≤5 s), then re-sample with SEED=20260807
python3 bench/differential/z3_screen.py            # -> results/z3_screen.jsonl
# 3. re-derive sample/selected.json from the screen (see bench_diff.py / the
#    original bench_smt.py sampling logic; keep SEED=20260807 for continuity,
#    or bump it and re-baseline the numbers below)
```

## Baseline numbers (measured with this harness)

**The primary metric is `trusted_total`** (run with `--validate-models`): the
number of solves the solver can actually back up with a model that satisfies
the formula. `solved`/`agree_z3` overstate it – they count `sat` answers whose
emitted model z3 rejects. Differential run vs z3 4.16.0, sample seed 20260807,
release builds, τ=10 s, `--validate-models`:

| build | solved | agree_z3 | disagree | sat_model_invalid | sat_trusted | unsat_trusted | **trusted_total** |
|-------|-------:|---------:|---------:|------------------:|------------:|--------------:|------------------:|
| main (`965285b`)                | 125 | 121 |  4 |  6 | 45 | 61 | **106** |
| oz (v0.3.2 `7fb36aab`)          | 156 | 140 | 16 | 50 | 46 | 53 |  **99** |

oz solves 31 more than main but is **less trusted** (99 < 106): 50 of its 103
`sat` answers emit a model contradicting the assertions, and it is 4×
unsounder. Re-scoring also surfaced **main's own model-layer defects** (6
unjustified sats; 2 are a `build_model` construction bug on correct-verdict
sats, plus a `Model::eval` false-alarm) – pinned in
`nixie-solver/tests/model_soundness_regressions.rs`. Every oz-over-main "win"
beyond 3 confirmed solves + the `bench_679` soundness fix is unsound,
bogus-model, or family-suspect. Full analysis: `VALIDATED_RESCORE.md`.
**`trusted_total` is the number the gate defends** (`--baseline` keys on it
when the run used `--validate-models`).

The pre-validation verdict-only table (for continuity with older notes):

| build | solved | agree z3 | disagree (soundness) | timeout/unknown |
|-------|-------:|---------:|---------------------:|----------------:|
| oz (v0.3.2 `7fb36aab`)           | 159 | 143 | **16** | 95 |
| main (`ebbced38`)                | 123 | 119 |  4    | 147 |
| integrate post-vhard7-fix (`d293d91db`) | 124 | 120 | 4 | 146 |

The 4 disagreements on `main` at the time (`storecomm_t3`, `bench_679`,
`ext_con_064`, `xs_8_13`) are long fixed: the guards in
`nixie-solver/tests/known_unsound_regressions.rs` are live tests that fail
on a `sat`, and all four answer `unsat` on every run since (measured on
2026-12-23 and 2026-12-24, unseeded and under ten seeds, `--seeds 1-10`). A
non-zero exit is therefore
acceptable for merge no longer: it is a wrong verdict, whatever the
instance.

Strategic read: v0.3.2 is **not** the gold standard – it is a net *regression*
on trusted solves (97 < 104), so "faithful to v0.3.2" is a statement about
mechanism, never a soundness justification. The validated portable ceiling is
+3 solves (qlock, RC-10, sum10_i_12) + the `bench_679` soundness fix; the real
completeness gap (145 main timeouts; QF_NIA 1/30 for every build) is not in
v0.3.2.
