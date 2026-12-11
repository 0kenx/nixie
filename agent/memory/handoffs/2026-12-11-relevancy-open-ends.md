# Handoff – the arm's open ends closed; the checker carries the knob (issue #157)

**Handoff** – 2026-12-11, evening, after
`2026-12-11-false-refutation-funexcept1.md`. Branch
`perf/relevancy-open-ends` on `main` @ `0bc37a54`; the commit `ae650951`.
The study is
[`../studies/2026-12-11-relevancy-open-ends.md`](../studies/2026-12-11-relevancy-open-ends.md).

## What landed

* The seven readers of a partial assignment that kept the relevancy arm
  (`NIXIE_SAT_RELEVANCY=2`) red (study §1): the Boolean bridge's stale
  polarity stamp; a compound Boolean argument never kept relevant; the
  string array a class merged with its own store, printed as the bare
  constant; the arrangement split left alone and its pair asked for again
  after it was decided apart; `(distinct a b)` over a finite index sort the
  printed-model reading could not decide; and the strict atoms of a
  collided committed-false equality, parked for the epoch – the collision
  gate keeps them now, before it blocks.
* **The checker carries the knob**: `SolverSettings`
  (`nixie-tla-check/src/settings.rs`) is the typed configuration every query
  site builds from; `--sat-relevancy=N` sets it; `spec/system/tla.md` §4.4
  says so.  `FunExcept1.tla` under the flag: `unknown` in 1.6 s where the
  plain search runs past 120 s; `F16.tla`: 65.8 s → 0.8 s at `--length=3`,
  past 120 s → 7.1 s at 6.
* A decision worth keeping (study §2): the SAT core does **not** exempt
  strict atoms from the relevancy memo.  It made every test green and cost
  the arm its own queries (`arr4` 0.72 s → 1.94 s).  The need is served
  where it shows – the collision gate – and only under the arm.

## Gates

* **nixie-solver lib and integration: 2 705 pass with the knob off and 2 705
  with it on** (2 706 each; `bv_odd_width_blast_differential` times out under
  the load, as on `main`).  Before, under the knob: 2 676 and 21 failed.
  nixie-sat 1 159; nixie-tla and nixie-tla-check 733.
* `tests/relevancy_open_ends.rs` (seven, knob on; all fail without the
  fixes), `ground_values/tests.rs` (+1).  clippy and rustfmt clean.
* **The 253-cell parity, knob off: 0 MISMATCH, every cell as in the standing.**
  Under `--sat-relevancy=2`: the forty standing cells and the nine the plain
  search times out on, 0 MISMATCH, every cell in `main`'s class
  (`FunExcept1` and `pr.tla` answer `unknown` in seconds where `main` times
  out; the other seven as `main`).
* z3 differential, knob off: 0 soundness flags, 0 disagreements, one verdict
  change (`5.smt2` timeout → `sat`).  Knob on: 0 soundness flags, 0
  disagreements, 97 models validated (the plain search: 94); twelve verdict
  changes against the knob-off run – four recovered, four `unknown` the
  plain search decides (study §6), the rest timeouts at the limit.

## Open, in order

1. **Whether the arm becomes the default** is a decision, not a bug: it
   answers `unknown` on four differential cells the plain search decides
   (three QF_UF of the quasigroup classification, one QF_UFLIA) and on two
   parity cells' full-length queries; it is 15–130× faster on the
   array-update shape and decides `pr.tla` in seconds.  Each refusal is a
   reader to find, one at a time; the measure is the differential under the
   knob.
2. The nine cells under the arm (study 2026-12-10 §3): seven still time
   out – the satisfiable full-length query over functions of sets is the
   sets-and-functions thread; two are now `unknown` in seconds.
3. `NIXIE_THEORY_CONFLICT_DUMP` cannot print arrays or sets (previous
   handoff).
4. The knob-off parity and differential ran at a load of 35–65: a quiet
   re-run is cheap insurance, nothing more.

## Tools of the day

* `nixie-tla check --sat-relevancy=2 SPEC` (the flag is in the binary; no
  hack).  A wrapper that appends the flag serves the parity harness:
  `outputs/perf-rel4-2026-12-11/nixie-tla-arm`; `MAX_CELLS` defaults to 40
  – name it with `CELL_IDS`.
* `tests/relevancy_open_ends.rs` runs each reader under the typed knob
  (`ctx.solver_config()` / `set_solver_config`) – the way to pin an
  arm-only behaviour in the default suite.
* The unknown-site finder: replace every `return SolverResult::Unknown` in
  `check.rs` by a print of `line!()`, run, restore – it named the
  arrangement round and the collision gate today.
* `pkill -f` a pattern that occurs in your own command line kills the shell
  that runs it: `parity-arm.lo[g]` in the same command as
  `wc -l < …/parity-arm.log` did.  Kill by pid.
