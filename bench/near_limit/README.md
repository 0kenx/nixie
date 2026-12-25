# near_limit: goals with constants near the limits of `i64`

`fuzz.py` generates small random QF_LIA and QF_NIA goals whose constants sit
within a few units of `i64::MIN` or `i64::MAX`, runs a nixie binary on each,
and keeps the ones the solver crashed on. The generator is seeded: the same
`N` and `SEED` are the same goals on every binary, so two builds compare by
count and by the files kept.

```
python3 bench/near_limit/fuzz.py target/release/nixie /tmp/nl 2000 11
```

Five seconds a goal, eight at a time, no corpus and no z3. A crash is any
exit but 0 and the cap's, or a panic on stderr: the same two things the
differential harness filed as `unknown` until 2026-12-25.

## Why it exists

The 64-bit rationals the arithmetic computes with overflow in their own
`floor` and `ceil` when the numerator is within a few units of a limit
(`num-rational` 0.4.2, issue #143, open), and in plain addition when a left
side near one limit meets a right side near the other. Under ADR 0032 every
build checks overflow, so each is a stop, not a wrong answer – and a stop is
still not an answer. The first was a two-atom QF_LIA goal found by hand; this
script says how many more there are.

| tree | crashes of 2,000 (seed 11) |
|---|---:|
| `main` at `24ce581f` | 243 |
| + overflow-free rounding (`nixie_math::rational::r64`) | 140 |
| + the direct integer overflows in the model search and the LIA builder | 108 |
| + checked accumulation in the model search's `build` | 14 |

(In a debug build; the release binary of the last row keeps fifteen: two
more that a debug build answers before its search reaches the overflow.)

Thirteen of the fifteen left at this tree are overflows: nine in
`LinExpr::add_constant` under the CDCL path's `assert_cmp`, and one each in
a `search`'s subtraction, in the combination's `build_tight_graph`, in
`root_cut_loop`'s coefficient multiplication, in `nixie-nlsat`'s
`try_bounded_integer_enum`. The fourteenth is not a crash in release: the
simplex's atom-row canary fires in a debug build, and in release the solver
answered **`unsat` where z3 has a model** (kept as
`g241` by seed 11; the only wrong verdict among the 2,000, on `main` as on
this tree before the exits were guarded). A refutation that names a detached
row answers `unknown` in every build now.

Comparing verdicts, not only exits: `KEEP_ALL=1 fuzz.py BIN /tmp/all 2000
11` keeps every goal; run z3 beside the binary on them. The regression file
`nixie-solver/tests/near_limit_literal_regressions.rs` holds goals from
every family the tree has closed; the study is
`agent/memory/studies/2026-12-25-near-limit-constants.md`.
