# Guide: the shared build slots

> **Guide** – describes the tree as it is, not a requirement; verified
> against the tree that added the pool, on `main` at `36257238`
> (2026-12-21): every command below was run in the development shell. The
> rule is [`spec/system/engineering.md`](../../../spec/system/engineering.md)
> §1.8 and the decision is
> [ADR 0033](../../../spec/ADRs/0033-shared-build-slots.md); the scripts are
> `scripts/cargo-slot/`.

In the development shell (`nix develop`, or `direnv allow` once) `cargo` is
the shim `scripts/cargo-slot/cargo`. A build leases one of two shared build
directories – the slots – compiles there, and links its final artifacts into
the checkout's own `./target`. Every checkout of the repository shares the
two slots, so a dependency is compiled once for all of them and a checkout's
`./target` holds links rather than a build.

## 1. What a command does

| Through `cargo`, the shim | What happens |
|---|---|
| `build`, `check`, `clippy`, `nextest archive`, `doc`, `rustc`, `rustdoc`, `fix` | leases a slot for the build, records what the build used (the roots), releases it when the build exits |
| `run`, `bench`, `test --doc` | leases a slot and holds it until the program or the doc tests exit: they are not restarted, so nothing displaces them |
| `nextest run --archive-file X`, `nextest list --archive-file X` | no lease: the tests run from the archive's own copy, and the slot is free meanwhile |
| `test`, `nextest run` or `nextest list` without an archive | refused, exit 2: tests run from an archive (§4) |
| anything else (`metadata`, `fmt`, `add`, `deny`, `machete`, `audit`, `install`, `publish`, `clean`, `watch`, `fuzz`) | the real `cargo`, no lease |
| `CARGO_TARGET_DIR` or `CARGO_BUILD_BUILD_DIR` set, `--target-dir` given, `NIXIE_CARGO_SLOTS=0` | the real `cargo`, no lease: the opt-out, for what cannot build in the pool (§5) |
| a checkout at a revision without `scripts/cargo-slot/` | the real `cargo`, in its own `./target`; the refusal of `test` applies there too |

A `+toolchain` prefix is transparent: the build leases as usual, on that
toolchain. A command typed outside the development shell, or in another
repository, is the real `cargo`: the shim only leases inside this one.

## 2. The queue

A slot is leased to one checkout at a time, and a checkout submits at most
two builds at once, which run in order. A third submission, a queue of ten or
more, or a queue of more than three whose oldest has waited over twenty
minutes is refused with **exit status 75**. That is the queue speaking, not a
failed build: nothing was compiled. Weigh whether the build is needed, and
submit it again later.

| On stderr | Meaning | What to do |
|---|---|---|
| `cargo-slot: waiting for a build slot (queue position N)` | every slot is leased | wait; `just cargo-slots` shows the holders |
| `… has reached its build admission limit; wait and retry` (75) | two builds of this checkout are already admitted | wait for one to finish, or evict the one that is not needed (§3) |
| `cargo-slot: long build queue (N waiting, oldest …)` (75) | the queue is long | retry later; a loop that resubmits on 75 and sleeps is fine, stopped before the sources change |
| `slot N yielded for emergency compilation; requeued first` | `NIXIE_CARGO_EMERGENCY=1` displaced this build, which can restart | nothing: it runs again before the others |
| `slot N yielded for garbage collection; requeued first` | a collection asked for the slot | nothing: it runs again |
| `cargo-slot: sccache server unavailable …` | the dependency cache could not start | the build goes on without the cache |

`NIXIE_CARGO_WAIT_FOR_ADMISSION=1` waits for the checkout's own admission
instead of exiting 75. `NIXIE_CARGO_EMERGENCY=1` makes a
`build`, `check`, `clippy` or `nextest archive` displace at most one running
build that can restart; an emergency itself yields to a later one.

A harness that kills a foreground build by its top process alone may leave
the build's children alive and holding the slot: `just cargo-slots` shows
the holder with a `~` before its hold time. `just cargo-slots-evict slot N`
ends them (§3).

## 3. Looking, evicting, reordering

```bash
just cargo-slots                    # each slot: free, or its holder, hold time and command; the queue; tests running from an archive
just cargo-slots --disk             # bytes of each worktree in the idle slots
just cargo-slots-evict slot N       # end the holder of slot N, with every child that holds the lease
just cargo-slots-evict slot N --pid P   # only if P is the holder shown (or, for a holder marked ~, one of the processes holding it)
just cargo-slots-evict queue PID    # cancel one waiting build
just cargo-slots-evict queue all [--worktree PATH]   # cancel every ticket, or those of one checkout
just slot bump N                    # move the build at queue position N to the front
just disk                           # ignored artifacts in the checkout, the pool, the filesystem
```

Eviction freezes the holder's process tree, kills it, and waits for the lock
to be free. Never `pkill` by a pattern: the pattern matches the shell that
runs it.

## 4. Tests run from an archive

`just test` and `just t <package> [filter]` run
`scripts/cargo-slot/test-archive`: the build (`cargo nextest archive`) leases
a slot as any build does; the run (`cargo nextest run --archive-file`) takes
none and reads a private copy of the binaries, which no later build of the
checkout replaces under a running test. Both select the same package set
(`--workspace --all-features --lib --bins --tests`), as every recipe does,
so `just t nixie-sat` builds the whole workspace's test binaries and runs
the selection.

By hand, with an archive kept from one run to the next:

```bash
cargo nextest archive --workspace --all-features --lib --bins --tests --archive-file target/tests.tar.zst --zstd-level 1
cargo nextest run --archive-file target/tests.tar.zst -E 'package(nixie-solver) & test(/qf_ania_ce::/)' --no-capture
cargo nextest run --archive-file target/tests.tar.zst --run-ignored only -E 'test(pete_cxs_bp_is_unsat_on_every_trajectory)'
cargo nextest list --archive-file target/tests.tar.zst
```

An archive is stale once a source changes: build it again. A run from an
archive takes no slot, so it starts while every slot is busy.

`just test` makes a private archive under `target/nextest-run/` and removes
it when it ends; while it runs, the archive and its extracted copy are
transient disk there, about one and a half times the test binaries. A run
killed hard (`kill -9`, a power cut) leaves its `target/nextest-run/archive.*`
behind: remove it by hand.

Doc tests are compiled by rustdoc as they run, so no archive can carry them:
`just test-doc` leases a slot and holds it for the run.

Each run's tests make their scratch under a directory of the run's own,
`$TMPDIR/nixie-run.XXXXXXXX`, removed when the run succeeds and kept for a
day when it fails (`cargo-slot: the scratch of the failed run is kept: …`);
each run removes the kept ones older than a day. The tests of a worktree
still need the corpora ([`corpora.md`](corpora.md)).

## 5. What stays outside the pool

| Build | Where it builds | Why |
|---|---|---|
| `just fuzz-run`; `cargo fuzz` with `CARGO_TARGET_DIR` naming `fuzz/target` | `fuzz/target` | the fuzz workspace is its own, on a nightly toolchain, and cargo-fuzz runs the target through `cargo run`, which would hold a slot for the whole run ([`fuzz/README.md`](../../../fuzz/README.md)) |
| Miri (`nix develop .#debug`) | `target/miri` | the debug shell puts no shim on the path, and cargo-miri names a target directory of its own |
| `just recursion-gate` | `./target` | the audit reads the MIR the compiler emits into the directory it names (`scripts/recursion_audit.py`) |
| `nix build`, `nix flake check` | the Nix store | the flake's builds have no shim on the path |
| a checkout at a revision without the shim | its own `./target` | until it is rebased |

`NIXIE_CARGO_SLOTS=0` is the correctness escape hatch, never a way around a
queue: a build that used it says so in its handoff (§9).

## 6. Checkouts

The pool is `.nixie-cargo-slots/` in the main checkout, gitignored, linked
from `.git/cargo-slots` so every worktree finds it under the same path.
It lives on the filesystem of its checkouts, because the final artifacts are
hard links: a worktree on another filesystem still leases, and cargo copies
its artifacts instead of linking them; the roots collection names such a
checkout as a blocker of `--apply`.

When a checkout takes a slot another checkout used, the shim drops the
fingerprints of the workspace's own crates in that slot first
(`invalidate-local`): a checkout never reuses a unit compiled from another
checkout's sources. The dependencies, which no checkout edits, stay and are
shared as they are.

## 7. Disk

The pool is never deleted by hand.

```bash
just disk                            # the pool's slots beside the checkout's own artifacts
just cargo-slots-gc                  # live preview of what is cold (busy slots are estimated, not touched)
just cargo-slots-gc --apply          # collect it: asks restartable builds older than three minutes to yield their slot
just cargo-slots-gc --mode roots     # judge by the recorded roots of live worktrees: retired units go after an hour
just cargo-slots-gc all --apply      # every build unit and incremental cache
just slots-gc-disable slot N         # keep a slot's caches until `just slots-gc-enable slot N`
./scripts/cargo-build-gc.sh --dry-run --hours 48 target   # a build directory outside the pool
```

A build also collects its own slot at start, at most once per six hours,
removing what nothing has read or written for a day (access times: the
filesystem mounts with `relatime`). The ages are `NIXIE_CARGO_GC_HOURS` (24)
or `NIXIE_CARGO_GC_DAYS`, `NIXIE_CARGO_GC_MODE` (`atime` or `roots`),
`NIXIE_CARGO_ROOT_HOURS` (6) and `NIXIE_CARGO_RETIRED_HOURS` (1), and the
preview takes the same options as flags (`--hours`, `--days`, `--retired-hours`).

`just clean` removes this checkout's `./target`, which holds links: it frees
little.

## 8. The dependency cache

A leased build compiles registry and Git dependencies through `sccache`
(`scripts/cargo-slot/sccache-rustc`), so one compilation serves every slot
and every checkout; the workspace's own crates always compile with the real
`rustc`. The server is the development shell's (`SCCACHE_SERVER_UDS`,
`~/.cache/nixie/nixie-sccache.sock`, the cache under `~/.cache/nixie/sccache`);
the shim starts it only when none answers, under a lock, and never stops it.
`NIXIE_USE_SCCACHE=0` opts a build out. `NIXIE_USE_SCCACHE=1`, the shell's
own opt-in, wraps every other build too.

## 9. When something is wrong

- **A build names call sites that compile** (`no method named …` on a line
  that is right): a unit in the slot is older than the source it was
  compiled from, which happens when a source is restored with an old
  modification time. `touch` the crate's sources so the unit compiles
  again. `NIXIE_CARGO_SLOTS=0 cargo …` builds in `./target` instead and is
  the last resort: say so in the handoff.
- **A slot stays held** after a build was killed: `just cargo-slots` shows
  the holder; `just cargo-slots-evict slot N` ends it, and so does
  `--pid P` with the holder's PID when the record is not trusted.
- **`cargo-slot: … not writable; using ./target`**: the pool belongs to
  another user or the disk is read-only; the build went on in `./target`.
- **The disk is full**: `just disk`, then `just cargo-slots-gc --apply`;
  a slot that keeps refilling is bounded by the number of feature sets and
  profiles the recipes select.
- **A build is refused (75) and must run now**: `just cargo-slots`; evict
  what is not needed, or wait. `NIXIE_CARGO_EMERGENCY=1` displaces one
  restartable build.

## 10. The variables

| Variable | Default | Meaning |
|---|---|---|
| `NIXIE_CARGO_SLOTS` | `2` | the pool's size; `0` builds in `./target` without the pool |
| `NIXIE_CARGO_SLOT_ROOT` | `.git/cargo-slots` | the pool's directory |
| `NIXIE_CARGO_EMERGENCY` | unset | `1`: displace a restartable build |
| `NIXIE_CARGO_WAIT_FOR_ADMISSION` | unset | `1`: wait for the checkout's admission instead of exiting 75 |
| `NIXIE_USE_SCCACHE` | unset | `0`: a leased build does not use the dependency cache |
| `NIXIE_CARGO_GC_MODE` | `atime` | `atime` or `roots` |
| `NIXIE_CARGO_GC_HOURS`, `NIXIE_CARGO_GC_DAYS` | 24 hours | the age a unit must exceed to be collected |
| `NIXIE_CARGO_ROOT_HOURS`, `NIXIE_CARGO_ROOT_DAYS` | 6 hours | in `roots` mode, how long a live worktree's root protects its units |
| `NIXIE_CARGO_RETIRED_HOURS` | 1 hour | in `roots` mode, the grace of a unit whose worktree is gone |

`just check-cargo-slot-scheduling` exercises the shim end to end in a
disposable pool – admission, queue limits, history, preemption, collection
and eviction – with a stub `cargo`; run it after a change to the scripts.
