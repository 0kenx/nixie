# Handoff: the reads' asks in line, and a scalar's number by its identity

**Date:** 2026-12-24
**Branch:** `perf/tla-reads-next`, on `main` at `87abbd7d` (0.4.9, #330
merged)
**Study:** `agent/memory/studies/2026-12-24-explicit-reads-asks-scalars.md`

## State

One step, with its test and the spec, pushed to `origin`; the pull request
against `main` is to be opened with `GITHUB_TOKEN` unset (`gh` falls back
to the keyring's account). Everything is in `nixie-tla/src/reads.rs`:

- `Hashes::ask` in line for the hit, `Hashes::miss` out of line;
  `Trees::is` and `Trees::at` in line, `Trees::alike` and `Trees::aside`
  out of line; `Learned` (a hash and a number) in registers, `Asked`
  three references.
- `Hashes::scalar` and `Hashes::slot`: the slots keyed by an identity
  (`Slot::key`), a scalar's by its `Ident` (`Scalar`), 4,096 of them apart
  from the 2,048 address slots (`SCALARS`, `SLOTS`); `learn` writes the
  number to the one the slot names.
- Spec: `spec/system/tla.md` §4 item 21.
- Test: `reads::tests::a_scalar_answer_is_numbered_once`.

## Measured

Release builds, `perf stat` on the P-cores, outputs identical without
timings. Against `main` at #330: `Syscall.ends` whole 137.9 → 115.4 G;
`Kernel` whole (eight threads) 920 → 851 G; `Sleeps` −7.2 %;
`Product.custody` −5.1 %; the corpus at 2,000 states −4.1 % (748 cells, no
cell worse, 161 heavy cells' outputs identical, every exit code the same).
Against TLC 2.19 on `Syscall.ends`: 2,654 G against 115 G.

## Verified

- The three TLA crates from one archive: 1,009 passed, 1 skipped, built and
  run outside the pool (`NIXIE_CARGO_SLOTS=0 CARGO_TARGET_DIR=/tmp/nxp/target`).
- Clippy on the TLA crates, rustfmt, rustdoc, the gates that read sources.

## Not done

- `just verify` whole on this loaded box; the TLA crates' parts were.
- The corpus on eight threads before and after.

## Where things are

- `/tmp/nxp/prof/`: the PEBS profiles (`sys9.data` by instructions retired
  over the whole of `Syscall.ends`, with `-F time` splits in `sys9.txt`).
- `outputs/tla-perf-2026-12-24/` (gitignored): `nixie-tla-cand4` (the
  release binary of `main` at #330), `nixie-tla-cand9d` (this branch),
  `profip.sh`/`profip2.sh` (PEBS, the second with the phase times), the
  surveys, `cell.sh`, `survey.py`, `cmpout.py` (`SURVEY=` for the cell list).
- A profile by instructions needs `-e instructions:uP`: without PEBS the
  samples land on the instruction after a stall.
- `perf record -g` is refused at `perf_event_paranoid=2`, frame pointers or
  not: attribution is by instrumented counts (`WORK`, `ASKS`, `ALIKE` were
  temporary) and by differential runs.
