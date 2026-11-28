# 0004 – The fork tracks OxiZ release by release

**Date:** 2026-11-10 (recorded 2026-11-28) · **Status:** accepted

## Context

Nixie is a detached fork of OxiZ with substantial independent correctness,
exact-arithmetic, model-finding and SAT work that must survive. An absent
upstream filename does not establish an absent feature: the capability may
exist under another shape. Merging upstream commit by commit would either
discard the fork's work or import heuristics that never passed a landing
gate.

## Decision

No merging. Each OxiZ release is audited; the fixes and features this
solver lacks are ported one at a time behind this fork's own tests; each
port is recorded in the upstream-ports ledger under agent memory, and never
as a "(ported from upstream vX)" comment at the port site.

## Consequences

- A heuristic control upstream introduced without a landing gate is not
  ported as a default.
- Package metadata names this repository and maintainer; upstream's
  copyright stays in the source headers, `LICENSE` and
  `THIRD_PARTY_NOTICES.md`.
- The ledger is the only record of which decisions were made upstream.
