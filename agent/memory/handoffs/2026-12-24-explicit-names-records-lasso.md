# Handoff: the explicit search against TLC and Apalache – names, records and the lasso search

**Date:** 2026-12-24
**Branch:** `perf/tla-search-next`, on `main` at `6ceee477` (0.4.9, #327
merged)
**Study:** `agent/memory/studies/2026-12-24-explicit-names-records-lasso.md`

## State

One step, with its tests and the spec, pushed to `origin`; the pull request
against `main` is to be opened with `GITHUB_TOKEN` unset (`gh` falls back
to the keyring's account):

- `nixie-tla/src/kera.rs`: `freeze_order` and `Name::cmp` by rank
  (`TEXT_RANKS`), `Name::hash32`.
- `nixie-tla/src/value.rs`: `Fields` with an index by the name's hash
  bucket (`Index`, `bucket`), the reads as loops without the stack budget,
  `PartialEq for Fields` by the changes of one base, `Pairs::get_str` and
  `Pairs::get_int`.
- `nixie-tla/src/eval.rs`: `apply_ref` reads a function of strings or of
  integers by its key.
- `nixie-tla-explicit/src/lasso.rs`: `Envs::only` as names scanned, the
  product's `Pair` of lent environments with `eval_in`, `Scratch` with the
  components' buffers and an epoch, `tarjan` over the allowed states, the
  restriction's allowed states from a per-state mask (`enabling`).
- `nixie-tla-explicit/src/lib.rs`: `freeze_order` at the end of
  `Spec::prepare_limited`.
- `scripts/recursion_allowed.txt`: the seven `Fields` lines dropped, the
  functions loops now.
- Tests: `kera.rs` (`name_tests`), `value.rs` (`overlay_tests`,
  `pairs_tests`).
- Spec: `spec/system/tla.md` §3 items 8 and 10, §4.14.

## Measured

Release builds, `perf stat` on the P-cores, outputs identical without
timings. Against `main` at `6ceee477`: `Kernel` whole (1.3 M states, eight
threads) 1,114 G → 920 G; `Syscall.ends` whole 147.6 → 137.9 G;
`Product.custody` −3.7 %; `Sleeps` −3.3 %; the corpus at 2,000 states
−2.6 % (734 cells, 161 heavy cells' outputs identical, every exit code the
same). `Kernel`'s peak moves within 1.0–1.1 GB: the components' buffers,
kept.

## Verified

- The three TLA crates from one archive: 1,008 passed, 1 skipped, built and
  run outside the pool (`NIXIE_CARGO_SLOTS=0 CARGO_TARGET_DIR=/tmp/nxp/target`,
  the disk and the load of the box making the pool's build an hour).
- Clippy on the TLA crates, rustfmt, rustdoc, the gates that read sources,
  the public API ratchet (1158, at the ceiling: `freeze_order` is named by
  `nixie-tla-explicit`).

## Not done

- `just verify` whole on this loaded box; the TLA crates' parts were.
- The corpus on eight threads before and after.
- The checks kept by their reads: 160 asks a step on `Syscall.ends`; and
  `Value`'s reference counts (a ninth of a search). The study's *What is
  left*.

## Where things are

- `/tmp/nxp/`: the outputs of every measured run; `prof/` the profiles
  (`profi.sh` samples by instructions with `-c`).
- `outputs/tla-perf-2026-12-24/` (gitignored): `nixie-tla-cand2` (the
  release binary of `main` at `6ceee477`), `nixie-tla-cand3` (this
  branch), the surveys, `cell.sh`, `cellx.sh`, `survey.py`, `cmpout.py`
  (`SURVEY=survey-cand2.tsv` for the cell list), `symdiff.py`, `cnt.py`.
