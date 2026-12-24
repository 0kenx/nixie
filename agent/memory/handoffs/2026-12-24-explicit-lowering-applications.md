# Handoff: the explicit search against TLC and Apalache – the lowering by applications

**Date:** 2026-12-24
**Branch:** `perf/tla-lowering-applications`, on `main` at `22ec8646`
(0.4.9), rebased from `d0d17ecb`
**Study:** `agent/memory/studies/2026-12-24-explicit-lowering-applications.md`

## State

One step, with its tests and the spec (`spec/system/tla.md` §3 items 12
and 13): PR #327, against `main`, open and awaiting review (`gh` needs
`GITHUB_TOKEN` unset on this machine: the keyring's account is the one that
is logged in):

- `nixie-tla/src/lower.rs`: `Lowerer::context` (an instance context by its
  content, `InstanceCtx::same`), `Lowerer::app_key` (an application by the
  body, the contexts by identity and the names in scope bound to lowered
  values), `app_hit`, `applied_again` (a node of the application's own with
  the root's mark), `keep_app`, `application_mark`, the frames
  `AppKept` and `MemberBody`.
- `nixie-tla/src/lower/frames.rs`: the `Inline` frame keyed before its scope
  is pushed, `MemberBody` under a pushed context, `PushInstanceCtx` sharing
  the context, the frames a taken application is charged to the budget.
- `nixie-tla/src/lower/modules.rs`: a member's body is pushed as
  `MemberBody` below the context's frames.
- Tests: `nixie-tla/tests/lower.rs` (two), `nixie-tla/tests/instance.rs`
  (one).

## Measured

Release builds, `perf stat` on the P-cores, outputs identical without
timings. The corpus of `sig-id/mitos` at `0792c0f8c` (734 configurations at
2,000 states, one thread): on `main` at `22ec8646`, 4,181 G → 2,748 G
instructions (−34.3 %); on `d0d17ecb`, 4,143 G → 2,712 G and, on eight
threads, 4,320 G → 2,892 G; the
preparation of `Syscall.ends` 21.5 G → 9.7 G, of `AppMergeQueue` 36 G →
16 G; the peak memory of a preparation −27 %. Against TLC 2.19 on whole
cells: `Syscall.ends` 2,654 G and 8.4 GB against 148 G and 124 MB (one
worker each). Apalache 0.63.0 refuses the corpus's models as written (type
annotations, the canonical `Spec`) and bounds its checks; on `Tokens` its
bounded check is 197 G where the exhaustive search is 0.27 G.

## Verified

- On `d0d17ecb`: `just t nixie-tla-check`: 697 passed, 1 skipped; `just t
  nixie-tla`: 238 passed. On the rebased branch: the three TLA crates from
  one archive, 1,004 passed, 1 skipped – built and run outside the pool
  (`NIXIE_CARGO_SLOTS=0 CARGO_TARGET_DIR=/tmp/nxp/target`, then
  `cargo nextest run --archive-file /tmp/nxp/tests.tar.zst`), `/media/data`
  having filled (761 MB left; 87 GB an hour later). That is the escape
  hatch §1.8 names, used for a disk and not a wait.
- The 148 heavy cells of the corpus at 2,000 states, before and after on
  both bases: outputs identical; all 734 exit codes the same on both.
- Clippy on the three TLA crates with the recipe's flags; rustfmt; rustdoc;
  the gates that read sources.

## Not done

- The corpus on eight threads: 4,320 G → 2,892 G, the exit codes the same
  (`outputs/tla-perf-2026-12-24/survey-base-w8.tsv`, `survey-cand1-w8.tsv`);
  the outputs on eight threads were not compared cell by cell, and the
  threads tests pass.
- `just verify` whole was not run to the end on this loaded box; the TLA
  crates' parts were.
- The search itself: `Kernel` is 1.1 T instructions, a third of it the
  liveness searches on one thread; the step checks of `Syscall.ends` are
  20 G of its 20,000-state search. The hash-consing's per-node work, the
  scope `HashMap<String, Binding>` per application and
  `instance_substitutions` per use are what is left of the preparation
  (the study's *What is left*).
- `just fmt` on `main` rewrites ten files of other steps (comment banners,
  em dashes in five studies): a `chore:` of its own, not this branch's.

## Where things are

- `/tmp/nxp/`: the outputs of every measured run (`*.out`, `*.err`,
  `*.line`), the `perf` profiles under `prof/`.
- `outputs/tla-perf-2026-12-24/` (gitignored): `nixie-tla-base` (the
  release binary of `main` at `d0d17ecb`), `nixie-tla-cand1`, the
  surveys (`survey-*.tsv`), `run.py` (one run, measured), `cell.sh`,
  `tlc.sh`, `apa.sh`, `survey.py`, `cmpout.py`, the build and test logs.
- Apalache 0.63.0: `/nix/store/dbrll5rw46awz6q2w3sc7i6y2yc087w5-apalache-0.63.0/bin/apalache-mc`
  (the parity harness's pinned path is gone from the store; the version
  is the one `bench/tla_apalache_parity` pins).
