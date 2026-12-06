# Study · The row cache is probed before the row is rebuilt

**Study** – 2026-12-06, on `main` at `aa1c763c` (block 7's landing, whose
binary is this study's baseline).  The lldb profile of the growing script
after block 7 put `rehome_stranded_row_bounds` at 9 % of the run, nearly
all of it under `cached_row_slack`: the re-homing sweep re-interns every
stranded row at every final check, and `cached_row_slack` built,
normalized and integer-tested the row's expression before it looked in
the cache – on every hit.  Landed in `nixie-theories`: 0.97–0.98 on the
growing and push–pop scripts, the search counters identical.

## The sites

`cached_row_slack` and `cached_row_slack_strict` intern the row of
`lhs ∘ rhs` for an atom: they collected the terms' variables, built the
`LinExpr`, normalized it and tested its integrality, then computed the
cache key and probed `atom_rows`.  On a hit – the row still defines its
slack – everything before the probe was discarded.  Each caller also
computed a key the callee ignored (`let _ = key`) and recomputed:

* `assert_bound`: `row_key(lhs, rhs, false)` for a strict or a non-strict
  atom, then the callee's own `row_key_strict` or `row_key(lhs, rhs,
  equality)` – one sorted, gcd-reduced key thrown away per arithmetic
  assertion, on the path every arithmetic atom takes;
* `assert_eq`: `lia_key`, a vestige of a "first assertion" gate the
  Diophantine bookkeeping no longer has (`lia_is_new = true`);
* the re-homing sweep: a key per stranded row per final check.

## What landed

The probe first, the rebuild only on a miss; the key computed once, by
the callee; the dead parameter and the three dead computations removed
(−12 lines).

Equivalence: a hit requires an `atom_rows` entry, which exists only with
the row it filed – so every term of `lhs` was interned when the row was
(`reset` clears the intern map and the row cache together; `pop` touches
neither), and the `intern` calls the old hit path made were idempotent.
The returned slack and the state after the call are what they were.

## Measured, before → after

Whole-process instructions, block 7's landing binary against this one,
`; stats` identical on every cell:

| script (`bench/incremental/`) | before | after | ratio |
|---|---:|---:|---:|
| growing, 500 / 1 000 / 2 000 checks | 10.58 G / 50.50 G / 268.8 G | 10.28 G / 49.32 G / 264.1 G | **0.972 / 0.977 / 0.982** |
| pushpop, 1 000 | 115.6 G | 113.2 G | 0.979 |
| chain, 200 | 21.14 G | 21.06 G | 0.996 |
| assuming, 1 000 (Boolean) | 11.10 G | 11.10 G | 1.000 |

## Measured and not landed

A second step – the key recorded on the `SlackForm` and the row cache
nested by form so the sweep reads its entry by reference, cloning and
rebuilding nothing on a hit – measured 0.968 / 0.973 / 0.980 against this
landing's 0.972 / 0.977 / 0.982: inside the band for a struct field on
every row and a second map shape.  What the sweep still pays per
stranded row per check is the form's clone and one key; the re-home
itself (two bound writes under the current scope) is the design.

## Pins

The standing suites (`nixie-theories` in full); the probe cells and the
perf gate, counter-identical.  The change has no new behaviour to pin:
it is an ordering of the same reads and writes.

## Gates

In the handoff
([`../handoffs/2026-12-06-perf-backlog-125-block-7.md`](../handoffs/2026-12-06-perf-backlog-125-block-7.md)).
