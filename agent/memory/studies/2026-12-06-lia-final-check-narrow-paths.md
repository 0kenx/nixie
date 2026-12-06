# Study · The LIA final check's `BigInt` snapshot: narrow first, widen the result

**Study** – 2026-12-06, on `main` at `4ad77e80` (the baseline binary of
the perf gate, `precompile/11284780/nixie`; the two commits between add
documentation only).  The #102 study
([`2026-12-05-issue-102-incremental-prefixes.md`](2026-12-05-issue-102-incremental-prefixes.md))
profiled the growing incremental script and named its largest single
term: `lia_branch_and_bound` at 30 % of the run, most of it the final
check's widening of every integer variable into `BigRational` –
`Ratio<BigInt>::new` at 16 %, `BigInt::gcd` at 10 % – "though every value
here is a small integer", and pre-registered the shape: "a narrow fast
path (`Ratio<i64>` arithmetic with checked operations and the exact
widening only on overflow or for wide points) would keep the publication
exact and remove most of it".  Landed in `nixie-theories`: 0.69–0.77 of
the instructions on the growing and push–pop scripts, the search counters
identical, the probe cells neutral.  The scripts are `bench/incremental/`
(`gen.py`), whole-process instructions through the CLI on core 3.

## The sites

Four passes of the final check read the exact point value of every
variable, each read a `BigDeltaRational`: two `BigInt`s with a gcd, then
`fract`, `ceil`/`floor` and the ± 1 on them.

| site | when | what it does with the value |
|---|---|---|
| `ArithSolver::snapshot_lia_model`, the integer loop | at an integral leaf | rounds `r ± δ` to `r ± 1`, a fractional `r` by `ceil`/`floor`, and publishes |
| the same, the real loop | the same | instantiates `r + δ·δ₀` |
| `Simplex::delta_instantiation_exact` | the same, once | `δ₀` over every variable and bound, in `BigRational` |
| `Simplex::patch_int_columns` | every cut round's start | `has_inf_int` over every integer column, twice: the pre-read and the success read |
| `ArithSolver::find_fractional_int_var` | every B&B node | integrality, then the branch bounds |

## What landed

* `Simplex::narrow_point_value`: the assignment entry as a `DeltaRational`
  when the variable is on no wide channel (no wide defining row, no wide
  point), `None` otherwise – "take the exact path", never "no value".
  `Simplex::point_is_integral_exact`: `has_inf_int` through it, the exact
  read for a wide variable.
* `snapshot_lia_model`, both loops: a narrow point rounds in `i64`
  (`narrow_leaf_integer`: the remainder decides integrality, so an
  unreduced `Ratio` reads the same; every shift is checked), and only the
  published integer widens (`BigRational::from_integer`, no gcd).  A
  `None` – a wide channel, an unresolved fractional point, a shift past
  `i64` – takes the exact path, which publishes the same value or
  declines; the two paths are one decision.
* `δ₀` on first use: the exact instantiation is an O(k) `BigRational`
  pass over every variable and bound, and a leaf whose reals all rest on
  no strict bound – every LIA leaf bounded only by atoms, every leaf of
  these scripts – never needs it.  The pass runs when the first real with
  an infinitesimal asks, and its narrow twin serves the narrow path.
* `find_fractional_int_var`: a resolved variable `continue`s with no
  allocation; a fractional one computes its bounds in `i64`
  (`narrow_floor_ceil`, `floor_ceil_big`'s rounding) and widens only them.
* `patch_int_columns`: both reads through `point_is_integral_exact`.

The published values are the exact paths' values: the same rational
arithmetic on the same inputs, in a narrower type, with every operation
checked and the exact path behind each decline.

## Measured, before → after

Whole-process instructions, the baseline binary against the candidate,
verdicts `sat` on every check in both arms:

| script | before | after | ratio | intermediate readings |
|---|---:|---:|---:|---|
| growing, 500 checks | 16.69 G | 11.71 G | **0.701** | integer loop narrow 0.948; + `δ₀` on first use 0.810; + `patch_int_columns` 0.701 |
| growing, 1 000 | 75.97 G | 55.00 G | **0.724** | 0.952; 0.825; 0.724 |
| growing, 2 000 | 374.8 G | 286.9 G | **0.766** | 0.959; 0.852; 0.766 |
| pushpop, 500 | 33.40 G | 22.98 G | **0.688** | 0.946; 0.802; 0.688 |
| pushpop, 1000 | 160.7 G | 116.9 G | **0.727** | 0.952; 0.828; 0.728 |
| chain, 100 / 200 | 2.03 G / 21.95 G | 1.88 G / 21.33 G | 0.928 / 0.972 | the chain's cost is the replay's pivots, not the leaf |
| assuming, 500 (Boolean) | 2.88 G | 2.88 G | 1.000 | no arithmetic |

`; stats` is identical on every cell before and after: `conflicts=0`,
the same `decisions`, `propagations` and `theory_props` (growing 500:
`theory_props=125250`; pushpop 1 000: `decisions=1498500`).

What the first two steps left, by an lldb sampling of `growing_1000` (311
stacks; perf's call-graph sampling is denied on this machine):
`patch_int_columns` 12.5 % inclusive, all of it `point_value_exact`'s
widening – the third step.  After it the final check is 29 % of the
script (`ArithSolver::check`), of which `make_feasible` 11 % is the
simplex proper and `rehome_stranded_row_bounds` 9 % the replay's row
journal; the published model's settling is 22 %, and the goal surveys'
hash sets (`collect_int_uf_args`, `goal_is_quantified`) 13 % – the
per-assertion pipeline the #102 study recorded, the next item.

## Pins

* `narrow_leaf_rounding_agrees_with_the_exact_rounding`: the two narrow
  roundings against the `BigRational` ones, verbatim, over positive and
  negative, integral and fractional points, under each sign of the
  infinitesimal, at the `i64` walls, in a reduced, an unreduced and a
  sign-unnormalized spelling.
* `big_from_narrow_is_lowest_terms`: the widened value equals
  `BigRational::new`'s for the same spellings, `i64::MIN` included.
* `narrow_leaf_paths_publish_the_exact_leaf_values`: through `check` –
  `x > 5/2` publishes 3, `x < 5/2` publishes 2, `x > i64::MAX` publishes
  `i64::MAX + 1` by the exact channel, and both bounds together publish
  the integer between them.

## Gates

The gates at the landing are in the handoff
([`../handoffs/2026-12-06-perf-backlog-125-block-7.md`](../handoffs/2026-12-06-perf-backlog-125-block-7.md)).
