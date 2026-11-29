# 0022 – A dependency has a reference, and a feature selects something

**Date:** 2026-11-29 · **Status:** accepted · **Extends:** [0015](0015-dependency-policy.md)

## Context

The crate table of the architecture page is generated from `cargo
metadata`, so it cannot drift from the manifests. The manifests drifted
from the code: workspace edges and third-party dependencies that no file
of the dependent named, features that gated no code and selected no
dependency, and entries in `[workspace.dependencies]` that no member
inherited. Each was kept by a manifest line, not by a use: compiled into
every build (an e-graph library, a thread pool, the CAD core's view of
the term language), and read as capability by anyone who planned work
from the table. Nothing checked the manifests against the code: `cargo
deny` reads the lockfile, the documentation gate reads the manifests.

## Decision

1. **A dependency has a reference.** A workspace edge is kept when a
   production file of the dependent names the crate (a bench target and an
   example count; a test module does not) – the architecture page's
   generator counts them and fails the documentation gate on an edge with
   none. A third-party dependency is kept when a source of the member names
   it – `cargo machete`, in `just lint`, fails on one with none.
2. **The one exception is stated twice.** A dependency that exists for
   feature unification and is named by nothing (a backend feature turned on
   for a transitive dependency on one target) carries its reason in a
   manifest comment and its name in `[package.metadata.cargo-machete]`'s
   ignore list. A reason without an ignore entry fails the lint; an ignore
   entry without a reason is a review finding.
3. **A feature selects code or dependencies.** A Cargo feature that gates
   no `cfg` and selects no dependency is deleted; "reserved" is not a
   reason to keep one, since a feature can be added later without a
   breaking change.
4. **A `[workspace.dependencies]` entry is inherited by a member.** An
   entry nothing inherits is removed; cargo warns about it on every build.

## Consequences

- The table a reader plans from lists the edges the code has.
- A dependency that is about to be needed is added with its first use, in
  the same change, with the reason ADR 0015 asks for.
- The per-crate `unused dependency` warnings cargo prints for
  configuration-conditional dependencies (`no_std` shims under `std`, a
  non-Linux fallback on Linux) remain: they name a dependency the other
  configuration compiles, which the manifests' comments say.
