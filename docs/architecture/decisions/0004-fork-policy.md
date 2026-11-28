# 0004 – The fork tracks OxiZ release by release

**Date:** 2026-11-10 (recorded 2026-11-28) · **Status:** accepted

## Context

Nixie is a detached fork of OxiZ. The fork has substantial independent
correctness, exact-arithmetic, model-finding and SAT work that must survive,
and `docs/studies/2026-11-09-upstream-0.3.4-migration.md` found that an
absent upstream filename does not establish an absent feature. Merging
upstream commit by commit would either discard that work or import
unmeasured heuristics.

## Decision

No merging. Each OxiZ release is audited, the fixes and features this solver
lacks are ported one at a time behind this fork's own tests, and each port is
recorded in `docs/UPSTREAM_PORTS.md` – not in "(ported from upstream vX)"
comments at the port site (issue #69 removed the last 79).

## Consequences

- Heuristic controls upstream introduced without a landing gate are not
  ported as defaults: the 2026-11-10 protocol audit withdrew the default
  guard-point sampler and expanded datatype candidate search that the 0.3.4
  migration had brought in.
- Package metadata names this repository and maintainer; upstream's
  copyright stays in the source headers, `LICENSE` and
  `THIRD_PARTY_NOTICES.md`.
- The ports file is the only record of which decisions were made upstream;
  a reader who wants the provenance of a fix reads it there.
