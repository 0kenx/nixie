# Handoff – `SatKnobs` is buildable by literal outside its crate, and the seeded differential ran: 2,028 decisive answers under ten seeds, none wrong

**Handoff** – 2026-12-23, on `main` @ `ae8c207f` plus this tree, rebased
onto `57a7af4f` (nine TLA+ PRs, a new crate and the version 0.4.7; no
solver, theory or CLI source between) at the landing. It
continues
[`2026-12-23-sat-seed-on-the-smt-path.md`](2026-12-23-sat-seed-on-the-smt-path.md)
(its first and second "next") and records
[`../studies/2026-12-23-the-seeded-differential.md`](../studies/2026-12-23-the-seeded-differential.md).
Rows worked: none; the two "next" of #305's handoff. Issues opened: none.

## Read this first

Six things cost the most to learn today.

1. **The seeded differential passed, and it is a gate the tree never had.**
   The 270-cell sample under ten seeds and unseeded, model-validated: 2,028
   decisive (cell, arm) answers, 0 disagreeing with z3, **no cell with two
   decisive verdicts across the eleven arms**, 1,010 models valid of 1,015
   `sat`. Before #305 every differential checked one trajectory per cell;
   this checked eleven, and the cross-seed property needs no oracle for
   half of what it says.
2. **The seeds move the cap boundary, not the verdicts.** Seven cells the
   unseeded run leaves at the 10 s cap are decided by some seed, none the
   other way; 171 cells are decided by all eleven arms, 23 by some, 76 by
   none. A single-seed gate at a cap both under- and over-counts a solver's
   reach by about seven cells in 270.
3. **The disk filled three times today, and took the work with it each
   time**: two arms of the differential (their results could not be
   written), and twice `just verify` at the recursion audit's own MIR
   build (exit 101, its output captured, in the minute the disk read
   zero). All were rerun when space returned; what was mine to free was
   one checkout's `target` (9 GB of my own release builds in the primary
   checkout). `df` before a long run; a run whose exit is unexplained gets
   its log read before its conclusion is; and a failed step is rerun
   alone, not the hour before it.
4. **Two notes in `bench/differential` excused a wrong verdict.** The
   script's docstring said the known-unsound instances "will trip exit 1
   on every run", and the README that a non-zero exit on four of them "is
   acceptable for merge". The guards are fixed and live; all four answer
   `unsat` on every arm today, and `vhard7` times out. Both rewritten.
5. **The public API ratchet could not see a type reached as a field's
   type.** `audit-pub` counts every `pub` name no other crate writes, and
   the re-exported `FreshSchedule` made 1,201 against a ceiling of 1,200 –
   while being the type of `SatKnobs::factor_sched`, a field of a table
   every front end names, and the very type a typed configuration needs
   to name to set that knob. A name scan has the blind spot by
   construction; the audit now exempts a type that is only ever the type
   of a public field of an item another crate names, lists those on its
   own line, and found **43** of them that the count had carried as
   unreachable (`LPBackend`, `LiaConfig`, `Rc2Options`, …). The ceiling is
   tightened from 1200 to 1158 with them. When a gate fails on a change
   that cannot have caused it, read what the gate counts before raising
   its ceiling.
6. **`git rebase -i --autosquash` without `GIT_SEQUENCE_EDITOR=true` waits
   on an editor for ever**, and a nextest filterset with one parenthesis
   off matches nothing at the cost of a four-minute archive. Both were
   yesterday's lessons in new clothes: the machine is patient, the gates
   are not.

## What landed

`nixie_sat::FreshSchedule` is public, re-exported beside `SatKnobs`, so
`SatKnobs { rng_seed: Some(7), ..SatKnobs::default() }` compiles in any
crate; the two `allow(clippy::field_reassign_with_default)` of #305's tests
are gone and those tests read as the idiom. A visibility, a re-export, a
doc test, two tests.

`scripts/unreachable_pub.py` exempts a type reached only as the type of a
public field of an item another crate names, lists those apart, and its
ceiling in `justfile` is 1158 (was 1200; 43 were the scan's blind spot).
`spec/system/engineering.md` §1.4 says the rule. `bench/differential`'s
two stale notes are rewritten, and the seeded differential is a study.

## Gates

* `just verify`: green at `ae8c207f` plus the change in one run, and at
  `57a7af4f` plus it in two – every step through `debug-only-gate` in the
  first, and from the recursion gate to `member-check` alone after the
  audit's MIR build died on the full disk (the environment gate's registry
  check and `audit-pub` at its new ceiling among them: 1,158 items, 13
  modules, the new crate changing nothing).
* `just test`: **10,956 run, 10,956 passed (5 slow), 21 skipped** at
  `57a7af4f` plus the change (10,936 / 10,936 before the rebase), the
  archive without fail-fast. A fail-fast run before it stopped on
  `qfidl_qlock_11_base_is_unsat`, the 20 s wall-budget pin load turns;
  it passes in both complete runs.
* `just test-doc`: green, the table's new doc test among them.
* No solving path changes: the release binary's `.text` is `main`'s size, and
  a doc test, a visibility and two test files are the whole diff.
* The seeded differential (on `main`'s solver at `ae8c207f`): study §2.

## Per row

**#305's next 1 (a seeded differential)** – done at the 10 s cap: study.
The 60 s cap, and the cells only it decides, are not run.
**#305's next 2 (`SatKnobs` literal)** – done.
**#305's next 3 (the CLI's `--stats` on the lazy bit-vector path)** – read,
not done: the engine's counters would be new fields of `SolverResult`
through the CLI's aggregation; a plumbing change of its own.
**#305's next 4 and 5** (`c7idw_s` under #261; `set_rng_seed(0)`) – not
touched.

## Artifacts (dev box, gitignored, `outputs/s294/seeded_diff/`, `outputs/s311/`)

The differential's `run.sh`, `rerun.sh`, `status`, `seed_<arm>/`, logs,
`cross.py`, `cross.txt`; this step's `verify.log`, `test.log`, `t.log`.

## Next, in order

1. **`bench_diff.py --seeds 1-10`**: the cross-seed check (one decisive
   verdict per cell) as an option of the script, its exit code carrying it,
   the README with it; then the 60 s cap.
2. **A seeded probe** (`smt_probe_ab.sh`): the same seed in both arms,
   per `spec/system/measurement.md` §4.2 – the measurement form both arms
   can take since #305.
3. **The CLI's `--stats` on the lazy bit-vector path**: the engine's
   counters through `SolverResult`, printed when the engine ran.
4. **`c7idw_s` under #261** (dearer on 7 of 10 seeds): which cycle the
   engine explains moves the search – a study with paired seeds.
5. **`set_rng_seed(0)`**: the fixed point, measured or left documented.
