# Study – issue #126: the simplex checks what moved

**Study** – 2026-12-03. The inputs are the `pts` family (n pinned points
`(= (f c_i) i)` over an uninterpreted function, no quantifier: n
assertions, no conflict), #82's `82-q` family (the same points under a
universal), the 25 SMT probe cells of `bench/perf_gate/smt_probe_ab.sh`,
the 75-cell sweep of the #71–83 pass, the 276-cell stride sample of the
in-repo SMT-LIB extract (20 s cap, 3 jobs, one P-core per job), the
`nixie-theories` and `nixie-solver` test suites in debug builds, and
`just verify`.  Measured at `2ab274a6` (`main`) and at the candidate, both
`cargo build --profile perf -p nixie-cli`; user-mode instructions under
`perf stat` on one core, the machine under a load of 11–15 from other
sessions.

## Question

`Simplex::check()` scanned every variable's bounds against each other and
every basic variable's assignment against its bounds after every
arithmetic assertion: 19.8 M row visits (≈ 3n²) over the 2 560-point goal,
a third of its cycles.  Can the checks visit only what moved, with the
same selections as the scans (the smallest violating variable id, the
first bound conflict in id order), and what does the bookkeeping cost
where the scans were cheap?

## What landed (`6d46365e`)

* `set_assignment` is the one writer of an assignment (twenty sites in
  five files).  A basic variable's rewrite marks it; a rewrite of the
  value already there marks nothing (`crash_basis` and `update_assignment`
  rewrite every basic variable after a pivot that deferred its recompute).
* `note_bound_change` marks the variable itself when basic, and for the
  bound-conflict look; never its column – a non-basic variable is snapped
  to its moved bound and its dependents are rewritten through the same
  writer (`on_nonbasic_bound_change`), or the recompute is deferred to
  `crash_basis`.  A pop restores weaker bounds and marks nothing.
* `basic_list_insert` marks the entering variable.
* `find_violating` and `bound_conflict_among_marked` visit the marked
  entries in place (no allocation per call): those within bounds are
  unmarked, those still violating stay marked until a visit finds them
  within bounds – the caller repairs one per call (its assignment or
  basis moves, and it is marked again) or declines (the conflict is
  reported, the state stays infeasible until a pop; the next scan must
  still find every one).  `state_feasible` keeps the full scan.
* In debug builds every choice is checked against the full scans.

## What the differential found before landing

1. A *returned* violation was unmarked with the rest; when the caller
   declined the repair (an unbounded row, the conflict reported), the
   next scan forgot it.  The winner stays marked.
2. Not only the winner: every entry still violating at a visit must stay
   marked, or the repairs after the first are forgotten.
3. The recompute after each pivot rewrote every basic variable's
   assignment, marking the whole basis each time (6.5 M visits at n =
   2 560, the full basis per check); a rewrite of the value already
   there marks nothing.
4. The first version of the bound-conflict look stopped at the first
   conflict in todo order, not id order; the fuzz suites caught it.

## The measurements

| cell | `2ab274a6` | `6d46365e` |
|---|---:|---:|
| pts 320 / 640 / 1 280 / 2 560 | 148 M / 304 M / 754 M / 2.10 G | 145 M / 290 M / 698 M / 1.86 G |
| 82-q 320 / 640 / 1 280 / 2 560 | 329 M / 706 M / 1.77 G / 4.87 G | 299 M / 590 M / 1.33 G / 3.31 G |
| `QF_UFLIA/mathsat/Wisa/xs_8_13` (search-dominated) | 13.63 G | 12.94 G |

Counters on `pts` at n = 2 560: 2 567 `find_violating` calls visiting
6.58 M entries, of which 6.55 M are entries still violating – ~2 555
basics that stay infeasible (the stranded proxy rows the combination
rehomes later), one repair per check, then the recompute's resource limit
ends the pass.  The old scan visited those too, three times over (every
row instead of the violating ones): the visits fall 19.8 M → 6.6 M and
the instructions by 11–32 %, not by the scan's 42 %.  The residual is
those rows, re-visited per check by old and new alike.

Gates on the candidate against `2ab274a6`:

* **Probe cells** (25): all counter-identical (the selections are the
  scans'), instruction geomean **0.973** – `avg20_true-unreach-call.i_0`
  0.90, the two `storecomm_invalid` `sat` cells 0.85 / 0.90, `xs_*`
  0.95–0.97, `juHashMapCreate` 0.99; `vlsat3_f30` / `dlx-pc` 1.003, `8`
  1.002.
* **75-cell sweep**: verdicts identical; wins `71-eqxy-400` 0.43,
  `74-select-*` 0.74–0.80, `73-distinct-*` 0.78–0.89, `71-eq-*` 0.92–0.97,
  `74-chain-*` 0.90–0.98, `82-q-*` 0.68–0.98; losses on the incremental
  cells `72-growing-2000` 1.059, `72-nested-2000` 1.052,
  `72-growing-1000` 1.037, `72-nested-1000` 1.032 and `76-core-lia-2000`
  1.050 / `-1000` 1.031 – the marks per bound change and per write where
  nearly everything is marked each check (a rebuild re-asserts every
  bound; a pop restores many), the price of the bookkeeping where the
  scans were cheap.  Everything else 0.997–1.006.
* **276-cell sample**: no verdict mismatch, geomean **0.9824**; every
  arithmetic family 0.95–0.99 (`QF_UFLIA` 0.948, `QF_ANIA` 0.957,
  `QF_LIA` 0.971, `QF_NIA` 0.973, `QF_AUFLIA` 0.977, `AUFLIA` 0.983,
  `QF_UFIDL` 0.989, `UFLRA` 0.995), the others 1.000; the worst single
  cells `hash_uns_05_05` 1.01 and `1429` (the run-to-run cell) 1.04.
* `nixie-theories` 2 185 tests and `nixie-solver` 2 615 tests green in
  debug builds with the differential on every call (the known load
  timeouts aside); `just verify` green.

## Artifacts

* None kept: the binaries, the sample and the profiles were under
  `/tmp/nixie-perf`, `/tmp/nixie-x` and their targets, removed at the end
  of the session.
