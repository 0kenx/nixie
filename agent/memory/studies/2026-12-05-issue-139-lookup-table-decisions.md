# Study · Issue #139: what the NEC lookup-table searches decide, and what they pay

**Study** – 2026-12-05, on `main` at `6ff57ef1`.  Issue #139 asked to
attribute the early decisions of the NEC `int_from_list/prp-51-46` and
`checkpass_pwd/prp-4-45` SAT cases – 5 083 and 7 990 `ite`s – to input
comparisons, numeric equality splits and ITE definitions, to count how
often a decision concerns a branch whose guard is still open, and to
recover a model within 20 s.  Measured, not landed: the attribution is
unambiguous, the one heuristic it suggests changes nothing, and the cost
is elsewhere.  Nothing in the study's wake changes a default.

## The reproducer

`QF_LIA/nec-smt/large/{int_from_list/prp-51-46, checkpass_pwd/prp-4-45}.smt2`,
the release CLI on core 3, the deterministic conflict budget in place of
the clock:

| budget | int_from_list | checkpass_pwd |
|---:|---|---|
| 1 conflict | 0.23 s, 16 753 decisions | 0.44 s, 25 774 decisions |
| 1 000 | 0.61 s, 51 538 decisions | 0.97 s, 72 046 |
| 5 000 | 4.0 s, 329 602 | 6.2 s, 329 227 |
| 20 000 | 23 s, 1 565 252 | 36 s, 1 476 237 |
| none | no verdict in 60 s | no verdict in 60 s |

z3 4.16: `sat` in 2.3 s – 9 334 conflicts, 591 659 decisions, 4.4 M
propagations.  Nixie's search has the same shape and a larger constant:
about 2.5 times the decisions at a comparable conflict count, and 12–15 µs
per decision against z3's 4.

## The attribution

With `NIXIE_TRACE_DECISIONS_FULL=1` (the legend now prints each variable's
term) over the first 1 100 conflicts of `int_from_list` – 57 717 decisions:

| decided atom | decisions |
|---|---:|
| a comparison between an `ite` result and a constant or another `ite` result (`(> 176 ite!59454)`, `(= ite!62717 ite!62716)`) | 30 196 |
| `(= ite-table!k!i ite!n)`, a table result against an `ite` result | 11 012 |
| a table result against a constant, or against another table result | 8 940 + 7 352 |
| an atom of the input (`(= 0 i9317)`, `(= 0 i7568)`) | 217 |

Every search segment runs 90–170 decisions deep between conflicts, and
every one of them but a handful decides a comparison between lookup
results whose guards are still open: the equality-`ite` flattening
(`ite_table.rs`) gives each table a fresh result and the implications
`(= index k) → (= result v_k)`; the input then compares results of
tables whose own indices are other tables' results (lists of lists), and
the comparisons' trichotomy atoms – `(> a b)`, `(< a b)` for every pair –
are what VSIDS decides, in variable order, before any guard.  The issue's
reading was right: these are decisions on inactive branches.

## The experiment the attribution suggests, and its result

`bump_table_index_guards` (`NIXIE_TABLE_GUARD_HINT=1`, `encode/distinct.rs`):
at the check's start, bump every table index's guards `(= index k)` and
prefer them true, so the search selects each table's row before it
compares results.  The guards are found and decided first (the trace's
first decisions become `(= 243 ite-table!8215!0)` and its kin); the
conflict count per decision is unchanged (1 025 segments in the first
1 100 conflicts, as before), and neither file answers within 60 s.  The
rows are selected, the results propagate, and the search goes on to
decide the next layer's comparisons just as deep.  The knob stays off.

## Where the time goes

pprof over the first 5 000 conflicts (4 s): `solve_with_theory_inner`
66 %, of which the trail's replay into the theories (`on_assignment`)
62 % – `process_constraint` 21 %, `assert_eq` 6.5 %, the `RowKey` hashing
4 %, `build_pin_index` 5 %, `pop_theory_scope` 4 %, EUF merges 3 %; the
assertion pipeline 29 % (the trichotomy clauses of 18 437 numeric
equalities, `ensure_numeric_equality_splits`, and the simplifier's
`eq_ite_rules`); the SAT core's own propagation under 10 %.  Per decision
about 16 theory propagations, each a `process_constraint` through the
assert paths – the per-decision constant z3 does not pay, and the one
that compounds with the decision count.

## What would be measured next

* The replay's constant: 16 `process_constraint` calls per decision on
  this shape, with `RowKey` normalization (sorting, gcd, hashing) per
  call; a per-check memo keyed on the parsed constraint's identity is the
  obvious candidate, and the ordinary-LIA cells would gate it.
* The nest: a table whose index is another table's result is a
  two-dimensional lookup; the flattening stops at one level.  Whether a
  nested flattening (the inner table's cases inlined as the outer's
  guards) collapses `int_from_list` the way the single-level pass
  collapses the tool-generated tables of #120 is a question for the pass's
  own study, with z3's 9 334 conflicts as the bar.
