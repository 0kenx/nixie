# The embedded engine's counters: the zeros in `--stats` were three different stories, and the one that was a gap is closed

Measured 2026-12-24, on `main` at `22ec8646` (nixie 0.4.9), with the change
this record lands: the embedded bit-vector engine's search is counted, and
`--stats` reports it.

## 1. What the handoff said, and what was true

The 2026-12-24 handoff's item 3 read: "the CLI's `--stats` prints zero
decisions on cells the lazy bit-vector engine decides
(`NIXIE_BV_UNIFIED=0`) – report or document." `bench_8480.smt2` answered
`unsat` in 0.6 s with `Conflicts: 0`; `bench_66.smt2` after four to nine
seconds, the same. The diagnosis was a guess, and wrong in both halves.

**Those two cells are decided by the preprocessing cascade, not by a
search.** With `NIXIE_BV_EQFRAG`, `SIMCASCADE`, `ASSERT_ASK`,
`DISPATCH_UNIFIED`, `ELIM_UNCNSTR` and `UNIFIED` each off in turn, both
cells still show zero conflicts and zero decisions in the main core *and*,
with the counters of §2 in place, in the embedded engine: no CDCL search
runs on them at all. A goal of 36,864 `bvadd`s over `let`-bound
applications is rewritten to a constant before any bit is blasted. The
zeros in `--stats` were the truth about CDCL search; the seconds are spent
in the rewriter, which has no counter in `--stats` at all.

**And on the default route an ordinary bit-vector goal is searched by the
main core**, whose counters were always reported: the unified route sends
pure QF_BV goals through the main CDCL core with unified bit-blasting, and
four small instances (a factoring constraint, its unsat twin, a division
circuit, a modular product) showed 0, 4, 68 and 0 conflicts there.

## 2. The gap that was real

On two routes the embedded engine alone searches a bit-vector goal – the
lazy route (`NIXIE_BV_UNIFIED=0`) and the eager dispatch
(`NIXIE_BV_DISPATCH_UNIFIED=0`: one bit-blast and one SAT run in the
engine's own instance) – and its counters were in no report. The engine's
`SolverStats` are zeroed by `reset()` once per check and again on every
repair round; only the conflict *budget* kept a ledger, and only of
conflicts. With the counters in place, the same instances:

| instance | unified (default) | eager dispatch | lazy route |
|---|---|---|---|
| `x·y = 221, 1<x<y<14` (unsat) | core 4 conflicts, 3 decisions | core 0; **engine 5 conflicts, 3 decisions, 1,869 propagations** | core 1; **engine 45 conflicts, 336 decisions** |
| `x/y = 7, x%y = 3, 100<x<200` (sat) | core 68 conflicts, 183 decisions | core 0; **engine 129 conflicts, 194 decisions, 76,906 propagations, 1 restart** | core 0; **engine 39 conflicts, 315 decisions** |

A search of a hundred conflicts and seventy-six thousand propagations, and
`--stats` said `Conflicts: 0`. On the lazy route both engines search and
neither report was whole. That is the gap, and it is not the one the item
named.

## 3. What changed

- **The ledger.** `BvSolver` charges, at the one place every embedded solve
  passes through (`charge_embedded_conflicts`, beside the budget's
  allowance), the delta of conflicts, decisions, propagations and restarts
  against a snapshot taken just before the solve – the same shape as the
  budget's, for the same reason: `reset()` zeroes the engine's own
  statistics, so a running total must be kept by the owner. Unlike the
  budget's it is never re-armed: a total for the solver's life.
  `nixie_theories::bv::EmbeddedStats`, read with `BvSolver::embedded_stats()`.
- **The record.** `nixie_sat::SolverStats` carries the four beside the
  core's own (`embedded_conflicts` and siblings): the record every consumer
  already aggregates (`nixie_solver::Solver::stats()`, the CLI's per-file
  sums, the DIMACS fast path's `absorb_stats`), so nothing downstream had to
  learn a second type. Never summed into the core's: two solvers' ticks are
  not one total (`spec/system/measurement.md` §1.5).
- **The report.** `--stats` prints a `; bv-stats:` line after `; stats:`
  (`conflicts=… decisions=… propagations=… restarts=…`), and in the human
  block one row, `Embedded BV: …`, only when there was such a search. The
  line's keys are on a line A/B scripts do not grep: they read `conflicts=`
  off `^; stats:` alone, and a key named `bv_conflicts=` would have matched
  their unanchored expressions.
- **The probe.** `bench/perf_gate/smt_probe_ab.sh` reads both lines and
  compares both engines' counters for identity, so a trajectory shift in the
  engine is a `COUNTERS-DIFF` now, where before it compared zero with zero.
  `spec/system/smtlib.md` §8.4 names the line.

## 4. Tests

Six. At the engine's own level the factoring instance is searched
(conflicts and decisions above zero), the ledger equals the engine's own
count after one check, and it outlives a reset. Through a `Context`, on
each route by the typed configuration: the eager dispatch's whole search
is the engine's (more than a hundred conflicts, the core's zero); on the
lazy route both engines search and each is counted apart (the core's
conflicts fewer than the engine's); on the unified route the core searches
and the engine is idle; and the counters are a total over two checks, an
exact equality, since the counters are deterministic – a second check of
one refuted goal searches nothing and is not a second search. Through the
CLI with the knob: the `; bv-stats:` line positive under the eager dispatch
with the row in the human block, and a zero line with no row on the unified
route. Three mutations, each caught: the ledger never charged (five of six
fail), the ledger re-armed with the budget (the total fails, and only it),
and the human row printed with nothing searched.

The first instance tried, `x·x = 2` over 8 bits, taught the first lesson
of §1 from the inside: at the engine's own level it is refuted by thirteen
propagations and no decision (a word-level ask settles a square that is
not), and through a `Context` it never reaches the engine at all.

## 5. What it does not do

- It does not count the preprocessing. `bench_66`'s seconds are still
  unaccounted for by any counter in `--stats`; a rewriter's work counter
  would be its own change.
- `run_gate.sh` is DIMACS-only and never has an embedded engine; the perf
  probe's standing sets have no bit-vector cell. The counters matter for
  bit-vector cells run ad hoc on the two routes, and for any standing set
  that grows one.
- The first three lines of §2's table are from one run each on a loaded
  box; the counters are deterministic, the routes are not in doubt, and the
  figures are for the shape, not the digit.

## 6. A handoff item that was void

The same handoff's next item 1 asked for `run_gate.sh` with `GATE_SEEDS=10`
on the #261 pair, as "the conflict-count view". `run_gate.sh` runs
`--dimacs` on every cell, and #261's change is in the difference engine,
which a CNF cell never reaches: on three gate-corpus cells under two seeds
the pair gives identical conflicts and decisions to the digit, and the seed
moves both. The gate would print 1.0000 and mean nothing. The item was
written without checking the tool's reach; the conflict-count view of #261
is the SMT probe's counters column, already in `paired261.log`.
