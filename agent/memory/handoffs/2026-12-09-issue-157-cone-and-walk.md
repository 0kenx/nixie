# Handoff – the cone of the invariants and the walked behaviour (issue #157), the solver's weak case found under it

**Handoff** – 2026-12-09, later in the day than
`2026-12-09-issues-156-157-186-191-195.md`, whose "next session's first
tasks" this one took up: issue #157. Branch `perf/157-coi`, rebased on
`origin/main` before it merged; the study with every number is
[`../studies/2026-12-09-cone-and-walk.md`](../studies/2026-12-09-cone-and-walk.md).

Another session worked beside this one all day: #191 was closed by
`3bc51c12` (the class-row read guarded only where a datatype merged the
chains; both mutants `Error`; the 253-cell bench at 0 MISMATCH), and #186's
type checker moved on `c186-strings` (`dfe892ee`: TLC's `\o` and
`ToString`). Its worktree is `../nixie-wt-c186`; the machine carried its
442-cell corpus runs (a load average of 14–28), which is why the timings
below are wall clock under load and each "before" was measured again on
the same morning.

## What landed

| commit | what |
|---|---|
| `nixie_tla::slice` | **the cone of the state invariants** (Clarke, Grumberg, Peled): `Init` and `Next` projected onto what the invariants can observe. An atom is kept when it reads a name of the cone; a conjunct that reads none is left out; a disjunct that reads none takes the disjunction with it (taken, it says nothing about the cone). 13 tests and the documentation example |
| `Bmc::check` | the sweep **over the slice first**, on a twin of the encoder into a term manager of its own. A `Sat` is a candidate: one pinned query on the specification; anything else – no confirmation, an undecided query over the slice – drops the slice for the run and the sweep starts over on the specification, which is then **bit for bit the unaided sweep** |
| the deadlock pass | **a behaviour of the full length, walked** before any query over the unrolling: the state it stands in pinned, a disjunct of `Next` drawn by `--seed`, the whole action when that one is not enabled, a fresh solver a step; believed only when the evaluator replays it; a dead end hands the question to the queries that ran before |
| `spec/system/tla.md` §4.7, §4.8 | both |

| sixteen counters, length 40 | before | after |
|---|---:|---:|
| `Inv0 == x0 >= 0` | 43.8 s | **64 ms** (the sweep 0.6 ms, the walk 48 ms) |
| `Inv` (all sixteen) | 43.4 s | 92 ms |
| `Bad == x0 < 3` | 57 ms | 57 ms, every variable in the trace |

The issue's acceptance: exponents 0.75 in the variables and 0.56 in
`--length` (wanted ≤ 1 and ≤ 1.2); **"within 2× of the hand-sliced
specification" is not met in wall clock** – 8×, all of it the walk, which
pins each variable at each step (the sweep itself is 2×). Said in the
commit and on the issue; the issue stays open for that line.

## Three things found, worth more than the feature

1. **The general path cannot find a path.** `Init ∧ Next@0 ∧ … ∧ Next@39`
   of the sixteen counters: z3 68 ms, nixie 44 s and 5 153 conflicts; a
   plain **conjunction** of the same equalities 3.0 s and 889 conflicts;
   forty incremental steps of it 186 s. The decision trace says why
   (study §2): the search guesses a complete assignment – 13 000 of 17 216
   decisions on the strict atoms of the trichotomy – and the theory refutes
   it at the final check, one conflict per pair of disjuncts per step;
   nothing propagates while the assignment is built. The study arm
   `NIXIE_APROP_ROW=1` halves it and is not a landing candidate
   (`2026-11-24-row-driven-arith-propagation-arm.md`, whose "next slices"
   A4 – `make_feasible` at every BCP fixpoint – and the closure are still
   the road).
2. **The pure difference-logic route answers it, and its models are wrong.**
   Declared `QF_IDL`, the same queries take 1.1 s, 44 ms and 0.44 s; the
   route is gated on the declared logic and the checker declares nothing.
   Routing undecided inputs structurally exposed **issue #201**: a model
   with `x1 = 2` for `x1 = x0 + 1`, on declared `QF_IDL` too; `Free.tla`
   went `Error` → `Unknown`. The routing is reverted and not in the tree.
   Fix #201 first, then route by structure: the column in study §4 is what
   it buys every integer-counter specification, `simulate` included
   (99 s → 0.45 s).
3. **The order of terms is part of the trajectory.** The slice encoded on
   the checker's own term manager shifted the specification's term order;
   `mis.tla`'s two-step inductive query took 234 s after it and 18 s
   before. A twin of the encoder alone did not help (sorts are a manager's
   own: a twin manager needs `Bmc::declarations` to re-derive them). The
   slice now runs in a manager of its own, and a restarted sweep is the
   unaided one query for query (17.9 s against 18.5 s).

And a lesson with a test attached: the first slice design kept sweeping on
a solver swapped in mid-run with the slice's `Init` term still in it, and
the deadlock pass that followed **missed a deadlock at length 8** that the
forty parity cells never saw (0 MISMATCH with that binary).
`tests/slice.rs::a_candidate_the_slice_invents_is_refuted_by_the_specification`
found it at depth 8.

## Gates

* The three TLA crates with every feature: 723 pass, 1 skipped.
* Clippy with the workspace's flags on `nixie-tla` and `nixie-tla-check`,
  all targets; rustfmt.
* `nixie-solver` is untouched: the routing experiment was reverted
  (`git checkout` of `check.rs` and `model_builder.rs`), and the solver
  suite it ran under it is not evidence either way.
* The Apalache parity harness, the 40 set- and sequence-heavy cells, on
  the final code (`3bc51c12` + this branch's feature commit): **40
  compared, 0 MISMATCH** – Agree-Ok 25, Agree-Violation 9, Declined 3,
  Inconclusive 2, OracleFailed 1 – and every verdict the one `main` gives
  on the same cells. Against `20742b88` the one cell that differs is
  EWD840 (`Unknown` → `NoError`: the other session's `3bc51c12`). The
  two designs measured on the way (§ "put aside" of the study) were 0
  MISMATCH too, the one that missed a deadlock at length 8 included: the
  corpus never asked that question, a unit test did. `mis.tla`'s
  `AvoidBug` cell is `Exit124` on both arms of that comparison (its 300 s
  under the day's load; `Unknown` inside 120 s on one earlier design, which
  stopped at depth 2 instead of 4). The log is
  `outputs/perf-157-2026-12-09/parity-157f.log` on the dev box.
* `just verify` whole: not run; `cite-gate`, `doc-gate` and `fmt-check`
  were.

## Where the issues stand

| issue | state |
|---|---|
| #157 | the cone and the walk landed; **open** for the walk's cost against the hand-sliced specification (8× in wall clock), which is the per-step pinning of every variable – a walk over the *cone* first, widened when it dead-ends, is the next thing to try |
| #201 | new: the pure difference-logic route's wrong models (reproducer, what narrows it, acceptance) |
| #156 | landed (`20742b88`); its deadlock query is what the walk replaces on the easy specifications |
| #191 | closed by the other session (`3bc51c12`) |
| #186 | the other session's, in progress (`dfe892ee`) |
| #20, #30, #31 | as the previous handoff leaves them |

## The next session's first tasks

0. **#201.** `DenseDlCore::value`'s potentials or their interning: a query
   of three atoms publishes `x1 = 2`. With it fixed, route undecided
   inputs structurally (the one-line change is in the study's history:
   `difference_logic_routing`, `matches!(declared, None | Some("QF_IDL"))`),
   and re-measure the counters *and* the corpus: every `nixie-tla` query
   that is all difference atoms goes down the route.
1. **#157's last line.** Walk the cone first: a behaviour of the slice with
   the variables outside it free is found in a fraction of the steps, and
   the specification is asked to complete it (the pins again, one query);
   widen to the specification's own walk when it cannot.
2. **The general path's satisfiable queries** (study §2): the A4 slice of
   the row-driven arm, or a theory relevancy à la z3's `th_relevancy` –
   decide only the literals a clause not yet satisfied names. Either is a
   solver project with its own protocol; the counters are its benchmark.
3. The full 253-cell standing on a quiet machine: this day's were all
   measured under another session's corpus runs.
