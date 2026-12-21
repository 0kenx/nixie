# 0033 – A build leases a slot of a shared pool; tests run from an archive

**Date:** 2026-12-21 · **Status:** accepted · **Extends:** [0009](0009-workspace-shape.md)

## Context

Work lands from worktrees ([`engineering.md`](../system/engineering.md) §7),
and a session builds in each. Every checkout compiled into a `target/` of
its own, so the dependency graph of the workspace – the same bytes for
every checkout, for every profile and every feature set the recipes select
– was compiled and kept once per checkout. On a host that runs several
sessions at once, that is the disk: the intermediates of one full test
build outsize the free space of the data disk, and a checkout is removed
when it lands, so what it compiled is thrown away with it.

Cargo's first answer is one target directory for every checkout
(`CARGO_TARGET_DIR`), and it fails twice. Every build takes the target
directory's lock, so one long build in one checkout stops every other
checkout from building at all. And a crate of the workspace has the same
unit directory in every checkout – the unit's key is the crate's path
relative to the workspace root – while its sources differ between
checkouts: a fingerprint of relative paths and modification times cannot
tell that a file in another checkout is another file, and a checkout
reuses an rlib compiled from sources it has never seen.

Cargo's second answer is the `build-dir`, separate from the target
directory: the intermediates are written to the build directory and the
final artifacts are linked into the target directory. That makes sharing
possible without sharing the artifact a checkout runs: the intermediates
can be pooled, and each checkout keeps its own final artifacts – provided
the handoff of a pooled directory from one checkout to the next is
managed, and only one checkout builds in a pooled directory at a time.

Tests have their own hazard. A test binary run from `./target` is a file
a later build of the same checkout replaces under it, and a test run that
holds a build lock for the minutes it only reads keeps every other build
waiting for nothing.

## Decision

1. **The pool.** In the development shell `cargo` is the shim
   `scripts/cargo-slot/cargo`. A build, a check, a clippy run or a
   documentation build leases one of the pool's build directories –
   `NIXIE_CARGO_SLOTS`, two – compiles there, and links its final
   artifacts into the invoking checkout's `./target`. The pool lives in
   the main checkout, outside Git's metadata, and every worktree of the
   repository shares it. It is collected by `just cargo-slots-gc`, and
   never deleted by hand.
2. **One lease, one checkout; the rest wait.** A lease is exclusive. A
   build that finds every slot leased joins a queue, first come first
   served among the checkouts that may run: a checkout submits at most
   two builds at once, and they run in order, one at a time. Exit
   status 75 is the queue's refusal, not a failure: a session that
   reads it weighs whether the build is needed and submits it again. A
   waiting build prints `cargo-slot: waiting for a build slot`, and that
   line means wait. `NIXIE_CARGO_EMERGENCY=1` lets a build displace one
   that can restart, and yields its own slot to a later emergency.
3. **A handoff drops what the pool cannot vouch for.** On taking a slot
   the shim discards the fingerprints of the workspace's own crates in
   that slot, so a checkout never reuses a unit compiled from another
   checkout's sources; the dependencies, which no checkout edits, are
   shared as they are and compile once for the pool through sccache.
4. **Tests run from an archive.** `just test` and `just t` build a
   nextest archive under the lease and run the tests from the archive's
   own copy, with the slot given back before the first test starts. The
   shim refuses `cargo test` and a `cargo nextest run` without an
   archive. A doc test is the exception: rustdoc compiles it as it runs,
   so no archive can carry it, and it leases a slot for the run.
5. **The pool is not left to dodge the queue.** `CARGO_TARGET_DIR`,
   `CARGO_BUILD_BUILD_DIR`, `--target-dir` and `NIXIE_CARGO_SLOTS=0` are
   for what cannot build in a pool – a fuzz target in its own workspace
   on a nightly toolchain, Miri, a gate that reads what the compiler
   emits into a directory it names – and for the one correctness escape
   hatch, a stale unit, which a handoff names. A checkout at a revision
   without the shim builds in its own `./target` until it is rebased.
6. **Linux.** The scheduler reads procfs; on any other host the shell
   puts the real `cargo` on the path and every checkout builds alone.

## Consequences

- A dependency compiled once serves every checkout, and a checkout's
  `./target` holds links to final artifacts rather than a build: the disk
  a session fills is the pool's, and the pool ages out what no build has
  used for a day. The pool is on the same filesystem as its checkouts,
  so the artifacts can be links.
- A build may wait, and a session treats 75 as later rather than as a
  failure. A build is cancelled with `just cargo-slots-evict`, which ends
  the whole process tree under its lease; a shim killed alone leaves its
  children holding the slot, and a pattern that matches the cancelling
  shell kills the session. `just cargo-slots` shows every holder and the
  queue.
- `./target` is no longer a build directory. `just clean` frees little,
  and a tool that reads intermediates from `./target` opts out of the
  pool and says so, as the recursion audit does for the MIR it reads.
  A final artifact in `./target` is the pool's file: a tool that would
  edit a binary in place copies it first.
- A pooled unit is trusted by its fingerprint alone, and a source
  restored with an old modification time can leave a stale unit in the
  slot. The crate's sources are touched so the unit compiles again; the
  escape hatch of rule 5 is the last resort, and a handoff that used it
  says so.
- The system is a set of scripts the tree carries and tests on its own:
  `just check-cargo-slot-scheduling` exercises queue limits, history,
  preemption and collection in a disposable pool, and a change to the
  scripts runs it.
