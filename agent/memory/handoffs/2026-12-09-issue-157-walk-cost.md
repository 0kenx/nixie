# Handoff – the walk's cost (issue #157's last line), the unrolling built after the walk

**Handoff** – 2026-12-09, evening, after
`2026-12-09-issue-201-dl-model-and-route.md`. Branch `perf/157-cone-walk`,
on `main` @ `f4b812c2`. The study is
[`../studies/2026-12-09-walk-cost.md`](../studies/2026-12-09-walk-cost.md).

## What landed

The specification's unrolling is built **after** the deadlock pass's walk,
not before it: on a clean sweep over the slice the checker spent 14 ms
building forty transitions into a fresh solver that the walk, when it
succeeded, never read. Sixteen counters with a one-variable invariant at
length 40: 43.6 ms → 30.9 ms (best of five, a loaded machine); the sweep
and the walk are all that remain. The forty parity cells: 0 MISMATCH,
every verdict as before.

## What was built, measured and put aside (the study has the table)

* **The cone walked first, the specification completing the path in one
  query**: the walk costs the cone's variables alone (3 ms), and the
  completion is the deadlock query with the cone's path pinned – 1.0 s on
  the counters, the other fifteen counters' choice a step still the
  search's. Not in the tree.
* Pins as one conjunction (31 ms → 31 ms), one solver for the whole walk
  with a scope a step (52–65 ms), the replay on the step's disjunct (the
  replay was 0.4 ms).

## Where #157 stands

The cone and the walk landed; the sweep is within 2× of the hand-sliced
specification; **the walk is 6.2×** (30.9 ms against 5.0 ms), all of it
the solver's per-atom work at a cold check – about 32 atoms a step at
14 µs, linear in the state variables. The issue stays open for that line,
and the next thing to try is on the solver's side: a cheaper cold check
(the trial query is 18 of the 31 ms), or a witness that needs fewer atoms
a step. A path of the cone alone is not a witness (it is why a slice's
`Sat` is a candidate), so the cone cannot supply one by itself.

## Also from this session, on `main`

* `30e1adf8` (#201) and `8f143cb3` (the route for an input that declares
  no logic) – see the previous handoff.
* `nixie-tla-check/tests/tlc_operators.rs` is unformatted on `main`
  (`cargo fmt --check` is red); it is the other session's file, from
  `eaf1353f` or before, and was left alone.
* Two cells of the z3 differential sample answer `unknown` on `main` since
  `3bc51c12` (QF_ANIA `avg20_…_3`, QF_AUFLIA
  `swap_invalid_t3_pp_sf_ai_00003_007`): on the tracker (#31), not chased.
