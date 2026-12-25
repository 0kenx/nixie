# Near-limit constants: one random goal in eight stopped the solver, and the harness filed the crash as `unknown`

Measured 2026-12-24/25, `main` at `24ce581f` (nixie 0.4.9) and the tree
that lands with this record.

## 0. What was found, in order

1. Digging into the QF_NIA cells of
   [the splitter's loop](2026-12-24-the-nia-cells-and-the-splitters-loop.md):
   one cell's sixteen leaves are all `unsat` under z3 and none is decided by
   nixie alone - and **two of them abort the process**. On `main`. A 28-atom
   conjunction of the cell's own templates, coefficients under a hundred.
2. The stack: `Rational64::floor`, overflowing inside `num-rational` 0.4.2,
   called from the relaxation engine's `interval_width`, under a search that
   had grown its own model values from 51 to above 2^60 in twenty-five nodes.
3. That arithmetic is in the dependency, and the dependency's `floor` and
   `ceil` overflow for any numerator within a few units of `i64::MIN` or
   `i64::MAX` (rust-num/num-rational#143, open; `master` still has it). So
   the question became: does a plain QF_LIA goal with such a constant reach
   it? **Yes.** A minute of random two-variable goals found three in six
   hundred. The smallest is two atoms:
   ```
   (assert (<= (+ (* 9 v0) (* 3 v1)) -9223372036854775807))
   (assert (>= v0 0))
   ```
   `sat`, and the process aborts. And one atom is enough:
   `(<= (* 2 x) -9223372036854775807)`.
4. A fuzzer over the regime (`bench/near_limit/fuzz.py`, seed 11, 2,000
   goals, five seconds each): **243 crash `main` - one in eight.**
5. The differential harness recorded a crash as `unknown` (`parse_status`:
   any exit but the cap's, with no verdict line, is an undecided cell), so a
   crash sat among the timeouts and never failed a gate.

Under ADR 0032 (2026-12-20) every build checks integer overflow, so each of
these is a stop. In a build without the check the same arithmetic wraps: a
wrong coefficient or a wrong bound, which is the shape of a wrong answer.
No wrap was reproduced - the checks are on - but a wrong answer was found
all the same (§5).

## 1. Three families

**The dependency's rounding.** `Rational64::floor` of a negative value is
`(numer - denom + 1) / denom`, and `ceil` of a positive one
`(numer + denom - 1) / denom`: for `-9223372036854775807/3` the intermediate
is `-9223372036854775809`, below the type. `v - v.floor()` overflows one step
later, in the subtraction. The tree had about fifty such calls on the 64-bit
rational across `nixie-theories` (the LIA branch-and-bound, the cuts, the
Gomory and tangent lemmas, the simplex's integer patching, the relaxation
engine, the model search); two of them, both in the simplex's integer
patching, had the *subtraction* checked and not the `floor` inside it, which
is the frame every hand-written linear goal died in (`patch_basic_column`). The big-rational sites cannot overflow and were left
alone.

**Unchecked accumulation in our own code.** `LinExpr`'s builders add with
`+=`; the model search assembles a relaxation with them, and a left side near
`i64::MIN` against a right side near `i64::MAX` overflows the expression's
constant. Ninety-three of the 243.

**Direct integer overflows.** The negation of a constant of `i64::MIN` in
the LIA equality builder's GCD check; the product of two enumeration spans;
a window's two ends; all in our code, all one line.

## 2. What changed, and what each round closed

| round | change | crashes of 2,000 |
|---|---|---:|
| `main` | | 243 |
| 1 | overflow-free rounding (`nixie_math::rational::r64`), every 64-bit site moved onto it | 140 |
| 2 | the direct integer overflows; two more `floor`s the first sweep's filter hid | 108 |
| 3 | checked accumulation in the model search's `build` | 14 |

(In a debug build at five seconds. The release binary of the last row keeps
fifteen: thirteen of the same sites, and two more a debug build answers
before its search reaches the overflow.)

**`nixie_math::rational::r64`**: `floor`, `ceil`, `round`, `frac` and their
integer forms, total for every value the type can hold. Floor and ceil by
Euclidean division; the fractional part is the remainder itself, in `[0, 1)`;
`round` keeps the dependency's rule, half away from zero, by a route that
does not add the denominator to the numerator. Six tests: the values the
dependency overflows on, by hand; the remainder and the floor completing each
other (checked in the big rationals - the 64-bit sum overflows on exactly
those values, which the first draft of the test did); the tie rule; agreement
with the dependency over a range where it is safe; a negative denominator;
and the dependency's own `floor` on that numerator under
`#[should_panic]`, which is the reason the module exists and holds only
because every build of this tree checks overflow.

**The relaxation engine's growth.** `interval_width` subtracts through the
checked helper, and a width that does not fit is what the engine already
calls an unbounded side. Every constructor of a split returns an `Option`.
And a value split is no longer made at a point beyond `MAX_SPLIT_POINT`
(2^48): a split point is the model's value for a factor, and on a goal of
unbounded factors each split can push the next model's values up by the
ratio of the coefficients; nothing in such a search converges, so the node
concedes - the `Unknown` it would have reached two or three nodes later, when
the next model values left the type altogether.

**Soundness of the substitutions.** `frac(v)` is `v - floor(v)` exactly;
`floor_i64` and `ceil_i64` are the dependency's where it does not overflow,
and its only where it does; `round_i64` is its everywhere. The two simplex
sites used to skip a patch when the subtraction overflowed and now always
take it; a patch is a cut the LP verifies, so one more attempt is sound.
`add_eq` at a constant of `i64::MIN` asserts the equation without the GCD
check, which can only ever have found a refutation. The window that runs off
the type declines the enumeration. No verdict can move from `sat` or `unsat`
to the other; what moves is stops becoming answers.

## 3. The harness

`parse_status` now returns `crash` for any exit but 0 and the cap's,
whatever the solver printed first - a verdict beside an abort must not hide
it. `summary.json` counts it (`crash`), the run prints `*CRASH*` with the
exit code and the cell, any arm's crash fails the run with exit 1, and
`--baseline` names a crash the baseline had none of (exit 2). Three tests,
one of them end to end with a fake solver that prints `unsat` and aborts; a
mutation restoring the old rule fails exactly the three.

The pinned sample holds no crash: both arms of the differential below report
`crash=0`, and a sweep of 3,000 VeryMax cells at three seconds on `main`'s
binary found none. The corpus does not reach this regime at these caps; a
hand-split leaf does, and so does any user who writes a 19-digit bound.

## 4. Tests in the tree

- `nixie-math`: six, above.
- `nixie-solver/tests/near_limit_literal_regressions.rs`: ten goals, each of
  which aborted `main` - the two-atom ones, the single-atom one, an equality
  at `i64::MIN`, and one from every fuzz family the tree has closed (the
  model search's `build`, the enumeration spans, the window, the repair's
  `floor`, the branch-and-bound's `ceil`). The contract is two things: the
  goal is answered, never stopped, and a `sat` or `unsat` is z3's. `unknown`
  is always allowed, so an improvement that turns one into a verdict does not
  fail the file. All ten in a second. The eleventh is `g241`: z3's `sat`,
  so `sat` or `unknown`, never `unsat`; four seconds, which is the search
  running to its budget before the refutation.
- `nixie-theories`, the relaxation engine: the leaf itself at the engine, six
  assertions over twenty variables, under a budget of forty nodes (the growth
  reaches the limit by the twenty-fifth); with the engine's file reverted it
  dies in the multiplication overflow, with the fix it concedes. The minimized
  sixteen-atom leaf did not pin the branch-and-bound's `ceil` once the cap was
  in - with the cap the engine concedes before that value exists - so it is
  not a test; the fuzz goal `g1021` is, and is in the pipeline file.

## 5. The wrong answer

The fuzzer compared exits. Comparing verdicts - every goal of the seed
against z3 - finds one it answers wrongly: `g241`, seven QF_LIA atoms with
constants near 2^62. z3 says `sat`, and its model was checked by hand in
exact integers, every constraint. The solver says **`unsat`**, on `main` and
on every round of this tree, in release, with exit 0.

In a debug build the simplex's atom-row canary stops it: an interned atom
row's slack must be `r` times its key form at the current point, and here it
is not - the row detached from the one that defined it (a pivot consumed that
row), so its bound constrains a variable the row no longer defines, and the
LP is refuted through it. The canary was a `debug_assert!`, class D in the
debug-only ledger: a stop in debug, nothing in release. Its row said so:
"caught for `sat` by the model check and for `unsat` by nothing."

**What changed.** The canary's per-row test is one method. The debug build
still looks at every row at the head of every check, and answers `unknown`
on a detached one instead of stopping. The release build checks at the
three refutation exits of `check` - the bound-crossing conflict, the LP's
infeasibility, the branch-and-bound's verdict - the rows each refutation's
core names, and answers `unknown` there too: a refutation that names a
detached row is not a refutation. One exact evaluation per named row, so the
cost is the core's size, and only on a refutation.

On `g241` it is the exit that fires, in the debug build as well as release:
the row detaches during the check that refutes through it. With both
canaries removed - the release shape before the fix - the regression test
fails with "answered Unsat where z3 answers Sat"; with only the exits
removed it passes in debug, because a theory's `unsat` above the root is a
conflict and the head-of-check canary catches the row at the next check.
That is why the test's mutation is both.

**What it does not do.** It does not find why the row detaches; the goal's
constants near 2^62 are the occasion and the stranding machinery
(`assert.rs`'s re-homing, the intern's rescale-into-width) the suspect. And
a detached row reached by another path to `unsat` - an assertion's own
conflict, propagation - is not covered; the ledger row says so and stays D.

## 6. What is left, by site

The fifteen at this tree in release, fourteen in debug: the thirteen
overflows - nine in
`LinExpr::add_constant` under the CDCL path's `assert_cmp` (the unchecked
`+=` in the generic builder, which every assertion path shares), and one
each in a `search`'s subtraction, in the combination's `build_tight_graph`,
in `root_cut_loop`'s coefficient multiplication, in `nixie-nlsat`'s
`try_bounded_integer_enum` - and `g241`, answered `unknown` now, its cause
unfound.

The campaign this points at is not more sites: it is `LinExpr`'s builders.
`add_term` and `add_constant` are the one unchecked addition every path
shares, with callers in the hundreds; made fallible, the honesty gate that
already turns the parser's overflow into `unknown` does the same for them.
The tree did this once before, for literals beyond 64 bits
(`2026-09-13-lia-wide-literal-arithmetic.md`); this is the same rule for
literals just inside.

## 7. Method

- Always `timeout` z3: on the minimized leaf it ran the rest of an hour,
  because the solver beside it had a cap and it did not.
- A dev build unwinds where a release one aborts (exit 101 against 134): a
  minimizer keyed on the return code saw no crash. Key on the panic text.
- The fuzzer's generator is seeded and single-threaded in its draws, so the
  same `N` and `SEED` are the same goals on every binary; that is what makes
  the column above a measurement rather than an impression.
- The sweep and the fuzz ran beside my builds at times; counts of crashes do
  not care, and no time in this record is taken from them.
