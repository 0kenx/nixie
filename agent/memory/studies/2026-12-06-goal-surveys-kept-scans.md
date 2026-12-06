# Study · The goal surveys, kept from check to check

**Study** – 2026-12-06, on `perf/125` after
[`2026-12-06-lia-final-check-narrow-paths.md`](2026-12-06-lia-final-check-narrow-paths.md)
(its candidate is this study's baseline).  The #102 study named the second
term of the growing script after the final check's snapshot: "the per-check
O(k) passes – the published model's settling (14 %), the goal surveys",
and in `assuming_500`'s profile "40 % of the samples are hash-set inserts
and rehashes under those passes" (`collect_int_uf_args`,
`goal_is_quantified`, `StaticFeatures::collect`, the bag/set/fp surveys).
Two of the surveys and one of the settling's passes are kept from call to
call here; the rest stand.  Landed in `nixie-solver`: 0.90–0.94 on the
growing script over the final-check candidate, the search counters
identical.

## The three sites

| site | when it ran | what it rebuilt |
|---|---|---|
| `Solver::collect_int_uf_args` | twice per check (the eager and the reactive case split) | a `visited` set over every assertion and ground instance, and the argument list |
| `Context::goal_is_quantified` | at every `sat` settlement – every check, and every `declare-const` and `declare-fun` after a `sat` | a `visited` set over every assertion and assumption |
| `Context::declared_const_value` | for every row of a reading (`printed_constants`) | the class map (`build_class_values`, a walk over every declared constant) – built eagerly for two arms that decline for a scalar sort |

All three are pure functions of terms and of the root list, and a term does
not change.  In an append-only session – every incremental script between
two `pop`s – the root list at check k + 1 extends the one at check k, so
the work over the first k roots is what it was.

## What landed

* `nixie_solver::goal_scan::KeptDagScan`: the terms a scan visited and
  the roots they were reached from.  `new_roots` answers `Continue` with
  the suffix when the new list extends the kept one, `Rebuild` when it
  does not (a `pop`, a rewrite, a reorder) and the kept set is dropped;
  `done` keeps the scanned list.  The accumulator beside it is the
  caller's, and starts over on a `Rebuild`.
* `collect_int_uf_args` keeps its scan, its `seen` set and its list in
  `ArithEncoding::int_uf_args`; the new roots are walked in order, in the
  per-root stacks the unkept scan used, over the kept `visited` set – the
  list is the one the unkept scan built.
* `goal_is_quantified` keeps its scan and whether a quantifier was found
  (`Reading::quantified`, a `RefCell` as `Context::bound_scan` is: the
  survey is read through `&self`); a `Rebuild` resets the finding.
* `declared_const_value` passes the class map's `OnceCell` to the two
  arms that may not need it; `datatype_class_value` builds it at the
  first field that reads one, `removed_array_arm` (which answers `None`
  always) only under `debug_assertions`.

## Measured, before → after

Whole-process instructions, the final-check candidate against this one
(`precompile/11284780` → the first candidate → this one), verdicts the
same on every check:

| script | baseline | before | after | ratio |
|---|---:|---:|---:|---:|
| growing, 500 | 16.69 G | 11.71 G | 10.58 G | **0.903** (0.634 of the baseline) |
| growing, 1 000 | 75.97 G | 55.01 G | 50.49 G | **0.918** (0.665) |
| growing, 2 000 | 374.8 G | 286.9 G | 268.8 G | **0.937** (0.717) |
| pushpop, 500 / 1 000 | 33.40 G / 160.7 G | 22.97 G / 116.9 G | 22.64 G / 115.6 G | 0.986 / 0.988 |
| assuming, 500 / 1 000 (Boolean) | 2.88 G / 11.26 G | 2.88 G / 11.26 G | 2.84 G / 11.10 G | 0.986 / 0.986 |
| chain, 200 | 21.95 G | 21.33 G | 21.14 G | 0.991 |

`; stats` identical on every cell.  The growing script has a
`declare-const` per step, and each one re-settles the published model:
`goal_is_quantified` and the class map were paid a thousand times over a
thousand rows.  `pushpop` declares everything up front and asserts nothing
new per check, so only the two scans per check move.  `assuming` pays the
other surveys (`StaticFeatures::collect`, the bag/set/fp presence scans,
`fp_atoms_need_theory`), which this study leaves where they are.

## Pins

* `goal_scan::tests::an_extending_root_list_continues_and_any_other_
  change_rebuilds`: the three outcomes of `new_roots`.
* The standing suites: `collect_int_uf_args`'s order is a trajectory input
  (the case split's "tightest-first" order), and the probe cells and the
  perf gate are counter-identical.

## Gates

In the handoff
([`../handoffs/2026-12-06-perf-backlog-125-block-7.md`](../handoffs/2026-12-06-perf-backlog-125-block-7.md)).
