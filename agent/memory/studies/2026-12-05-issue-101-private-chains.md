# Study · Issue #101: the private strict chain's ceiling, and where the shape lives

**Study** – 2026-12-05, on `main` at `a6bbce34` (issue #125's sixth block,
its first item).  Issue #101 asked to recognise maximal paths of
unconditional strict integer bounds whose interior variables occur nowhere
else and replace each by one endpoint bound, before the simplex builds its
rows – the chain of #73, whose cubic term survived the pivot work.  The
ceiling, the corpora's incidence of the shape and the control are measured
here; the verdict is a study, as #110's was.

## The ceiling

`bench/lia_perf/gen_chain.py` writes the reproducer (`chain_*.smt2`:
`x0 + 2y >= 0`, `y <= 0`, `xi < x(i+1)`, `xn <= B`, `B = n` sat and
`n - 1` unsat) and its projected form (`proj_*.smt2`: the same endpoints
and the one row `x0 + n <= xn`).  Whole-process instructions and
task-clock through the CLI, release, core 3:

| edges | verdict | chain | projected | ratio |
|---:|---|---:|---:|---:|
| 250 | sat | 178 M, 11.5 ms | 3.4 M, 1.8 ms | 52 |
| 250 | unsat | 83 M, 7.0 ms | 3.1 M, 1.8 ms | 27 |
| 500 | sat | 842 M, 38.3 ms | 3.4 M, 1.9 ms | 247 |
| 500 | unsat | 336 M, 20.2 ms | 3.1 M, 1.9 ms | 108 |
| 1 000 | sat | 4.97 G, 203 ms | 3.4 M, 1.9 ms | 1 460 |
| 1 000 | unsat | 1.67 G, 90.5 ms | 3.1 M, 1.9 ms | 537 |

The chain's cost grows by ×4.7 per doubling of `n` (an exponent near 2.2
on this range, the fill-in of #73's study); the projected form is flat in
`n`.  The projection's ceiling on this shape is three orders of magnitude
at a thousand edges.

## Where the shape lives

A textual proxy over the four integer-logics of SMT-LIB 2025 (17 121
files): every `(< a b)` atom over two plain identifiers, the longest path
whose interior variables occur in exactly their two edge atoms and the
declaration, nothing else:

| logic | files | with a private strict chain of ≥ 2 edges |
|---|---:|---:|
| QF_LIA | 13 306 | 0 |
| QF_UFLIA | 659 | 0 |
| QF_UFIDL | 628 | 0 |
| QF_IDL | 2 528 | 15 – `RVpredict_1`–`_10` (a 1 536-edge chain among 19 791 `<` atoms and 18 442 disjunctions), `_11`–`_15` (3–6) |

The proxy sees only the syntactic form `(< a b)`; a chain written as
`(<= (+ a 1) b)` or through `define-fun`s is missed, so the zero is a
lower bound on incidence in the strict shape the issue names.  The
`>`-only RVpredict files are found because their chains are written with
`<` between their two edge atoms.

## The control

`RVpredict_1`, `_2`, `_3` and `_10`: no verdict from Nixie in 300 s, none
from z3 4.16 on `_1` in 122 s.  The chain is not what blocks them – the
18 442 disjunctions of bounds are – and a projection would not change
their verdicts; the chain's own share of their cost is unmeasured and
unreachable behind the search.

## Verdict

Not landed.  The component gain is real and large on a shape that no
file of the four integer logics carries in the strict form the issue
names, and the landing adds risk on every LIA and IDL path: a recognition
pass over the asserted rows, a witness recipe for the eliminated interiors
in `get-value`, reason expansion for conflicts and cores, and invalidation
when a later assertion mentions an interior.  `spec/system/measurement.md`
§3.6 lands a component gain with a neutral end-to-end result only when
the landing adds no new risk; this one would.  The reproducer stays under
`bench/lia_perf/` so the question is re-asked the day a corpus or a user
shape carries private chains – and the RVpredict family is the place to
look first, once its disjunctions are decided.
