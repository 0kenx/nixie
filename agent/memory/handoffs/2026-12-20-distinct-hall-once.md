# Handoff – `vlsat3_c87`'s trillions were a scan per `distinct`; Hall's condition reads the atoms once

**Handoff** – 2026-12-20 and -21, on `main` @ `189a6e38` plus this tree
(begun on `bf97a0ed`; `main` moved seven times under it). It continues
[`2026-12-20-delta-acc.md`](2026-12-20-delta-acc.md) (its second "next") and
records
[`../studies/2026-12-20-distinct-hall-once.md`](../studies/2026-12-20-distinct-hall-once.md).
Rows worked: #264 (its first half closed; its second left open and sharper).
Not touched: #145, #147, #148, #150, #152, #158, #235, #260, #261–#263, the
rest of #215. Issues opened: none.

## Read this first

Seven things cost the most to learn today.

1. **The 4.39 trillion were the root, not the search.** `--decision-limit 1`
   on `vlsat3_c87` costs 4,388,531,068,403 instructions for one decision:
   384,743 root propagations at 11.4 million each. The issue's "a whole-root
   walk per decision" was my misreading of a conflict budget that cannot see
   a cost paid before the first conflict.
2. **It was one scan per `distinct`.** Hall's condition for integer
   `distinct`s (`distinct_hall.rs`, #218) walked the whole comparison-atom
   table for each of the goal's 192,370 `distinct`s, cloning two `BigInt`
   numerals per atom before discarding it. Now one walk per check; the same
   bounds in the same order, the same clauses. The root is a 230th of what
   it was (19.0 G), and the goal **solves**: `unsat` in 284 G, about two
   minutes pinned, the same 54,908 conflicts as `main`'s binary when it is
   given 852 s and 4,653 G; z3 agrees and takes 595 s.
3. **A truncated goal is a different instance.** The first 2,000 assertions
   are satisfiable in 1.6 T of search. Its root is a faithful prefix;
   profile the root (`--decision-limit 1`), never the search.
4. **A budget of one conflict still does not end on `c87`** – 600 s with no
   verdict once the root takes six seconds. That is #264's second finding,
   its own question, and still not investigated.
5. **A wall-time regression test cannot be both cheap and honest here.** The
   old cost is `distinct`s × atoms, the new roughly their sum times a
   constant that is still large: a goal that times out there costs seconds
   here. The guard is a count: a test-only counter of atom-table visits and
   a test with ten `distinct`s and with two hundred. It failed as designed
   on the old call (12,300 against 360,000).
6. **Three ways to measure nothing, or the wrong thing.** A file restored
   by rename is older than the build that replaced it: after the scratch
   that proved the test fails, cargo ran the stale binary and the test
   "still failed" (`touch` it). An `&` at the end of an `&&` chain
   backgrounds the whole chain, assignments included: launch lines built
   paths from empty variables. And `perf stat -x,` puts the count FIRST;
   its fourth field is nanoseconds: an hour of this day's "measured" roots
   were seconds.
7. **`main` changed profile under the measurements**: `0ddb853c` made
   `release` check integer overflow. A binary from before and one from
   after are not comparable in instructions; everything on the first page
   and in the gates is on the landing profile.

## What landed

`nixie-solver/src/solver/distinct_hall.rs`: `add_distinct_hall_lemmas` calls
`confined_ends` once and `confined_intervals` takes each `distinct`'s
arguments from that; a numeral is read only for an atom on an argument. The
ends stay `BigInt`. Tests: `the_bounds_are_read_once_for_every_distinct`
(the visit counter) and, in `tests/distinct_hall_intervals.rs`,
`groups_among_unrelated_bounds`.

Measured (pinned retired instructions, the landed tree against `main` as
it landed, one decision, the root phase):

| goal | `distinct`s | `main` → this tree |
|---|---:|---|
| `QF_IDL/vlsat3_c87` | 192,370 | 4,388,767 M → 19,027 M |
| `QF_IDL/vlsat3_c94` | 134,940 | 6,657,576 M → 33,187 M |
| `QF_UFIDL/vlsat3_l84` | 69,885 | 1,490,289 M → 19,761 M |
| `QF_UFIDL/vlsat3_l36` | 32,060 | 897,798 M → 15,667 M |
| `QF_IDL/vlsat3_c60` | 641 | 115 M (too small to matter) |

Whole `c87`: `unsat`, 283,688,991,712 instructions, about two minutes
pinned, 54,908 conflicts, 259,168 decisions. `main`'s binary on the whole
goal: `unsat` with every counter the same, in 4,653,426,232,314
instructions and 852 s – a sixteenth.

## Gates

* `just verify`: green on the landed tree, the ledger and recursion gates
  included, after two of mine on the way: a doc comment on a macro
  invocation (`unused doc comment`), and the test-only counter wanting its
  `// stateless:` reason (`state-gate`).
* `just test`: on the landed tree, **10,810 run, 10,810 passed (6 slow), 21
  skipped**, with `NEXTEST_TEST_THREADS=10`, at a load of 25 falling to 12.
  At nextest's default twenty threads this tree loses
  `pete_5s_family_instance_is_unsat` at the 180 s cap even at a load of 10:
  alone it takes 127.6 s on this base, against 79.5 s before `main`'s
  dependency bump, whose own record has four tests past the cap in a full
  run; and `nixie-spacer`'s
  `houdini_init_seeding_proves_jointly_inductive_system_safe` failed once
  in 5 s in the full run and passes alone in 0.07 s. `just test-doc`:
  green.
* `run_gate.sh`: PASS against the pinned baseline `750bab4b` (0.729 /
  0.825, n = 9) and against `main` (1.000 / 1.000 on every cell).
* `smt_probe_ab.sh` against `main`: 28 cells, verdicts and counters
  identical, instructions 0.9960 (`vlsat3_f30` 0.950, `vlsat3_c60` 0.939).
* `paired_instructions.sh` against `main`, `GATE_CAP=2400`: 12 cells, every
  conflict pair identical, 1.0000.
* Two binaries under a budget (`ident2.py`, 500 conflicts, a 300 s cap a
  run), on the landed tree: QF_UFLIA 250 of 250, QF_AUFLIA 250 of 250,
  QF_LIA 145 of 150, QF_UFIDL 149 of 150, QF_IDL 136 of 150 identical –
  **930 cells, 0 different**, 20 set aside by the cap.
* `bench_diff.py`, the 270-cell sample with model validation, z3 4.16.0,
  `main` first and this tree against it: 191 solved, 191 agree with z3,
  **0 disagreements**, 96 of 96 models valid – the same four numbers in
  both arms. Two verdicts differ, one each way, both cells at the 10 s cap
  (`hash_sat_08_03`, `xs_30_50`); pinned and serial both binaries answer
  `sat` on each with the same counters.
* `main`'s binary on the whole of `vlsat3_c87` (852 s): `unsat`, and every
  counter this tree's.
* `main` moved seven times under the landing. `0ddb853c` changed the
  profile (overflow checks in `release`); `6cc44567` and `96c78034` changed
  the release code: the solving-path gates and the measurements were redone
  after each. `23a91fac`, `6818f928`, `531a1b76`, `189a6e38` changed no
  production code of the solve, and there the landed build had the gated
  binary's `.text`.
* The box's disk filled during the gates (6 GB free, then none): `verify`
  failed in the recursion audit's MIR emit and `just test` died writing its
  output. My target directory gave back 40 GB (an incremental cache the
  test build regrows, and accumulated build-script output); the gates run
  with `CARGO_INCREMENTAL=0` now.

## Per row

**#264 – `vlsat3_c87`.** The first half is closed by the landing: the cost
was in the preprocessing, one scan per `distinct`, not in the SAT side's
propagation as the issue guessed. The second – `--conflict-limit 1` does not
end – stands, reproduced with the root fixed (600 s, no verdict); the
candidate is unchanged and untested. The comment on the issue says both.

**The family** (`vlsat3_c*`, `l*`): their roots are linear now, their
searches still long (`unknown` at a 170 s cap on `c94`, `c60`, `l36`,
`l84`). The 33 `vlsat3_l*` cells that #260's sweep could not cover still
outrun a decision budget: a root of 15–20 G is six seconds, and the first
decisions after it are the expensive ones. Not chased.

**#260 – the bound pass at the final check.** Unchanged; its next cut (the
stores) is a heuristic landing.

**#261 – #263, #147, #152** – not touched; their entries stand. The
difference engine is 35 % of `c7idw_s` natively.

**#246 / the knob.** Unchanged: off.

## Corrections made during the day

* The issue's framing (read this first, 1). Its comment carries the
  correction with the measurement.
* Two background jobs that measured nothing (read this first, 6); re-run.

## Artifacts (dev box, gitignored, `outputs/s264/`)

In the study's §6. `../bin/nixie-hall-v041` is the candidate,
`../bin/nixie-main-v041` the base.

## Next, in order

1. **#264's second half**: why a budget of one conflict does not end on
   `c87`. Put a counter or a trace on `resource_exhausted` and on the
   search's stop test; the run is reproducible in six seconds of root now.
2. **#261**, then #260's next cut (the stores, a heuristic landing), #262
   and #263.
3. **A root that is still heavy where it is big**: about 97 K instructions
   an assertion on `c87`, five times an ordinary root propagation; the
   profile after the change is flat. Worth one toggle on the encode path
   (`Solver::encode`) on the 32,000-assertion root before deciding it is
   the goal's size.
4. The previous handoff's item 3.
