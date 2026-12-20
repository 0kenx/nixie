# 0032 – An integer that overflows is a panic in every build; the competition binaries alone opt out

**Date:** 2026-12-20 · **Status:** accepted · **Extends:** [0024](0024-panic-policy-and-unsafe-policy.md)

## Context

rustc checks integer overflow in a debug build and, unless told to, in no
optimized one; the workspace's optimized profiles were not told to. The one
time it mattered, the wrap had the shape of a wrong answer: on 2026-09-13
the linear parser's accumulator computed `i64::MAX + 1`, which panicked in
a debug build and in `release` silently wrapped into a different
coefficient – a constraint that is not the one asserted, in a solver whose
every verdict is one coefficient away from being wrong. The panic is the
better outcome of the two, and only the debug build had it.

The site was fixed with checked arithmetic, and the other sites were
hunted by fuzzing the debug binary, where every unchecked overflow is a
loud panic. That sweep ran once, by hand; no build a user runs carried the
check, so every site it missed wrapped in silence (issue #252).

Decision [0024](0024-panic-policy-and-unsafe-policy.md) split `server`
from `release` for unwinding. Nothing split it for arithmetic.

## Decision

1. **`release` carries `overflow-checks`.** An integer that overflows
   aborts the run in `release` as it does in `dev`: a wrapped coefficient,
   bound or row is a wrong answer, and a wrong answer is a bug at n = 1
   ([`verification.md`](../system/verification.md) §2.1). Every profile
   that inherits `release` carries the check with it, and so does every
   build of the crates as a dependency that resolves to it.
2. **`competition` is the one opt-out, by name.** It is `release` without
   the check, for the binaries that compete: a solve run is one process
   that answers or ends under the runner's cap, and the runner does not
   read a panic. Nothing that ships to a user is built with it – not the
   `nixie` binary, not the servers, not the wasm package.
3. **The check is a property of the build, not of the source.** A host
   that links the crates into another workspace inherits that host's
   profiles; one that wants the same guarantee states `overflow-checks`
   in its own optimized profile, and the README's build section says so.
4. **The setting is read from the compiler, not assumed from the
   manifest.** `just overflow-gate` asks rustc for the `cfg` of each
   optimized profile and fails when a profile that ships is built without
   `overflow_checks`, or when `competition` is built with it.

## Consequences

- An unchecked overflow in optimized code is an abort naming its site
  everywhere but in the competition binaries. There it is still a wrap,
  and a competition build is only as safe as the tree the debug sweep and
  the gates ran on.
- Optimized code pays for the checks on every arithmetic operation on a
  fixed-width integer; the price was measured on the perf gate's cells
  before the decision and is recorded in the study that evidence lives in
  ([`engineering.md`](../system/engineering.md) §1.4).
- A third optimized profile: `competition` sits beside `server` as a named
  exception to `release`, in the other direction, with its artifacts under
  `target/competition/`.
