# Handoff – the paired probes under ten seeds: `SEEDS=n` in both instruction probes, and #261's cost under common random numbers – 0.795 over thirty pairs, with `c7idw_s` corrected

**Handoff** – 2026-12-24, on `main` @ `f40c56fb` plus this tree.

## Read this first

1. **`smt_probe_ab.sh` and `paired_instructions.sh` take `SEEDS=n`.** After
   the default pass, the cells once more per seed (`NIXIE_SAT_SEED=sd ×
   7919`, the gate family's ten), both arms under the same seed, and
   `seed_summary.awk` reports the ratio as a distribution: per pass, and per
   cell the spread between passes, widest first. `SEEDS=0` prints what the
   scripts always printed. Study:
   [`2026-12-24-the-paired-probes-under-ten-seeds.md`](../studies/2026-12-24-the-paired-probes-under-ten-seeds.md).
2. **Read the shape of a seeded report before its numbers.** My first real
   pair was #261's two binaries; every pass came out equal to the default,
   spreads of 1.000, and I nearly read it as "the effect is
   seed-independent". Both binaries predate #305 and ignore the row: the
   eleven passes were one pass eleven times. The summary names the arm now
   (`NEITHER ARM'S COUNTERS MOVED`, or `THE BASELINE'S` / `THE CANDIDATE'S`),
   from the counters the probes record, whether or not the ratios agree; a
   first wording keyed on the ratios called a same-binary floor "the seed
   moved nothing". Confirm a binary reads the seed (`--stats` under two
   seeds) before pairing with it.
3. **#261's record was unpaired, and its `c7idw_s` reading was wrong.** The
   2026-12-23 study compared each seeded candidate against the pre-#261
   solver's one trajectory, by necessity, and read `c7idw_s` as dearer on
   seven of ten seeds. Paired, against `main` with #261's merge reverted:
   0.948 / 0.740 / 0.716 over the ten seeds, thirty pairs 0.795 (unpaired
   0.8455; seedless over the three cells 0.951), and `c7idw_s` cheaper on
   six seeds, dearer on four, up to 1.146 on seed 63352. The default
   trajectory is the change's worst of the eleven on all three cells. That
   study carries a dated addendum.
4. **A counterfactual baseline is four minutes away.** A landed change can
   be paired after the fact: a detached worktree at `main`, `git revert
   --no-commit -m 1 <merge>`, `cargo build --release -p nixie-cli`. The
   binary keeps the seed row and loses the change; nothing is committed.
5. **A child that reads stdin eats the cell list.** The SMT probe reads its
   cells on the loop's stdin and the child inherited it; a fake solver with
   `cat "$2"` (an option, not a file) consumed the rest of the list and the
   loop ended early, silently. The child's stdin is closed in both probes.
   A fake that misbehaves is how a harness is tested; two of my fakes'
   three bugs were mine, and the third was the harness's.
6. **The summary has unit checks** (`test_seed_summary.py`: a synthetic
   table, every number computed by hand; eleven mutations that change a
   behaviour, each caught). Parse a report's rows by fields in a test, never
   by column spacing. An awk variable that is unset equals both `""` and
   `0`, so a flag passed with `-v` is compared as a string; and two string
   literals on consecutive lines are two statements, not one.
7. **Never edit a bash script while it runs.** Bash reads a script by byte
   offset as it executes; I added three comment lines to the twin's header
   during a chain that was executing it from the same path, and its second
   pass died with a syntax error on a line that `bash -n` had passed. The
   CNF twin's first seeded attempt ended there; the second, untouched, took
   14 minutes (cells of 6 to 110 billion instructions, a 150 s cap, both
   arms).

## What landed

- `bench/perf_gate/smt_probe_ab.sh`, `paired_instructions.sh`: `SEEDS`,
  `run_pass`, the per-(cell, pass) record for the summary, stdin closed to
  the child, a mismatching cell no longer a pair in the pass geomean.
- `bench/perf_gate/seed_summary.awk` (new), `test_seed_summary.py` (new,
  nine checks).
- `bench/perf_gate/README.md`: a Seeds section with the numbers.
- `spec/system/measurement.md` §2.2 names the tools (`GATE_SEEDS=10`,
  `SEEDS=10`); `agent/memory/guides/benchmarking.md`'s table row too.
- The study; an addendum to
  `studies/2026-12-23-sat-seed-on-the-smt-path.md` §4.2; this handoff.

## Gates

- `just verify`: green, in one run (no Rust in this change).
- `just test`: **10,967 run, 10,966 passed (10 slow), 21 skipped**, the
  archive without fail-fast at a load of 85–100; the one not passed is
  `houdini_init_seeding_proves_jointly_inductive_system_safe`, the 5 s
  wall-budget pin, which passes alone on a P-core in 0.049 s.
- `just test-doc`: green, 85 passed.
- `doc-gate`, `cite-gate`, `manifest-gate`, `env-gate`: green.
- `test_seed_summary.py` 9 tests and `bench/differential`'s 16: OK;
  shellcheck clean on both scripts.
- The measurements: floor (exit 0), #261 paired (exit 0, licensed), CNF
  twin `SEEDS=2` (exit 0: 1.0000 on every pass, 23 pairs).

## Per row

**Yesterday's next 1 (a seeded A/B probe)** – done, and it re-measured
#261 on the way.

**Yesterday's next 2 (the 60 s cap under seeds)** – not started.

**Yesterday's next 3 (the CLI's `--stats` on the lazy bit-vector path)** –
not started; `bench_8480`-style cells print zero counters there.

**Yesterday's next 4 and 5** (`c7idw_s` under #261; `set_rng_seed(0)`;
the grace) – not started; `c7idw_s` now has the paired seeds its
cycle-choice study wanted: dearer on four of ten, most on seed 63352.

## Artifacts (dev box, gitignored, `outputs/s405/`)

`bin/nixie-no261-f40c56fb`; `floor.log`, `dl261.log` (the false pairing),
`paired261.log`, `cnffloor.log`; `verify.log`, `test.log`, `testdoc.log`.
The counterfactual worktree `../nixie-no261` (detached, dirty with the
revert) is removed at the landing; its binary is kept here.

## Next, in order

1. `run_gate.sh` with `GATE_SEEDS=10` for the #261 pair – the
   conflict-count view of the question the instruction probe just answered.
2. The 60 s cap under seeds, for the differential's 76 never-decided cells.
3. The CLI's `--stats` engine counters on the lazy bit-vector path, then
   trajectory identity by counters.
4. `c7idw_s`'s cycle choice under paired seeds (#261): which cycles the
   dearer seeds pick.
5. `set_rng_seed(0)`'s fixed point; the differential's one-second grace.
