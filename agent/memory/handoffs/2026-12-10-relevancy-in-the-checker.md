# Handoff – the arm in the checker: the storm, the ∅ set, and what still blocks the timeout cells

**Handoff** – 2026-12-10, afternoon, after
`2026-12-10-relevancy-partial-assignment.md`. Branch
`perf/relevancy-checker`, on `main` @ `982a8872`; the commits `b210d23f`,
`915bd24d`. The study is
[`../studies/2026-12-10-relevancy-in-the-checker.md`](../studies/2026-12-10-relevancy-in-the-checker.md).

## What landed (the knob still off by default)

* `b210d23f`: `refine_set_disequalities` no longer reads an unassigned set
  equality as denied (the arm's first build minted a storm of witnesses and
  the checker reported a false deadlock on `FunExcept1.tla`).
* `915bd24d` (**#205**, `main`'s defect, knob-independent): a set of
  datatype values publishes its elements.  Three causes: the element's
  value was the built-in tuple (the install refused the sort silently), the
  parse-back did not know a set's element constructor, an element could
  spell a constant the model values.  `MC_ERC20`'s one-step successor
  query: `sat` in 1.2 s under the arm (plain search 43 s).

Gates, knob off: nixie-solver lib and integration 2 694 pass (the
`bv_odd_width_blast_differential` cell times out under the load, as on
`main`); clippy and rustfmt clean on the files touched. Under the arm:
2 690 of 2 696. The z3 differential with `--validate-models` on
`915bd24d`, 266 cells at a load of 10–15: 0 soundness flags, 0 z3
disagreements, 92 `sat` (85 models validated by z3, 7 with no model text to
validate – `hash_sat_05_12` prints an empty `(get-model)` on the previous
build too), 36 `unknown`, 30 timeouts, 101 `unsat`; against the `8f143cb3`
standing the two #201-era cells are the verdict changes (`unknown` →
`sat`). `outputs/perf-rel-2026-12-10/diff-205.log`.

## What the ten timeout cells do under the arm (study §1, §3)

`pr.tla` and `FunExcept1` answer `unknown` in seconds instead of timing
out; `Fix365_ExistsSubset2` stays OK; the other seven time out as on
`main`.  Six of the seven spend the time in the deadlock pass's
full-length query – `Init ∧ Next@0..k`, a satisfiable query over functions
of sets (`MC_ERC20`: five transitions of 85–340 KB, no answer in 100 s under
either search; one step alone is 1.2 s under the arm); `PizzaOrder` and
`y2k` in unsatisfiable invariant queries the arm does not touch.  That is
the "general path's satisfiable queries over sets and functions" thread.

## Open, in order

1. **The false refutation** (study §2) – **explained and fixed, #206**
   (`2026-12-11-false-refutation-funexcept1.md`): the pin propagation's
   conflict for an already-assigned arrangement atom cited one witness's
   bound where the refutation rested on two; it fires on the plain search
   too (`pr.tla`, `FunExcept1`, `mis.tla`).  The original note follows.
   Under the storm the checker's
   persistent solver proved `Unsat` for a query the plain search answers
   `sat` to.  Every clause the storm minted is valid; which step turned a
   valid set into a false one was not known.  Reproduce with
   `outputs/perf-rel-2026-12-10/nixie-tla-rel3` on `FunExcept1.tla`
   (`check --inv=Sanity`) before that binary is cleaned up; the same shape
   in the CLI did not converge, so the reproduction is the checker's.
2. The six tests red under the arm (previous handoff; two changed – study
   §6), then the differential under the arm, then the checker carrying the
   knob through its own configuration.
3. #205's trace side: a TLA trace or `get-model` of a set-valued function
   domain printed ∅ before the fix; worth a glance at `nixie-tla`'s trace
   rendering of such domains on `main` after it.

## Tools of the afternoon

* `outputs/perf-rel-2026-12-10/runcells.py <label>=<binary> <ids> <timeout>`:
  the harness's cell preparation and `NIXIE_TLA_TIMES=1` laps, one line
  per cell; `hack.py`: the one-line experiment that puts the arm's knob in
  the checker (never committed).
* `NIXIE_TLA_DUMP_QUERY` writes `dl_j<k>.smt2` only when the successor
  query is reached; "the full-length query" is *asserted* when its lap is
  printed and checked after – the time after that lap is the check's.
* `/tmp` lost `hack.py` and `gen.py` mid-afternoon (a cleaner): both are
  under `outputs/perf-rel-2026-12-10/` now.
