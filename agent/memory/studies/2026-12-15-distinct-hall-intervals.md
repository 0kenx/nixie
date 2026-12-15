# Overloaded intervals on a bounded `distinct`: a clause at the root, and the `unknown` behind the reproducer

> **Study** – dated 2026-12-15; issue #218, one of the tracking issue's
> additional targets.  Two findings: the rule the issue asks for, and the
> defect that made its reproducer answer `unknown` rather than search.
> `main` at `a033035e` is the base.

## Question

Ten integers, eight confined to `[0, 6]` and two to `[0, 60]`, all
distinct: more arguments than the window has values, yet the default CLI
answered `unknown` (n = 10, 12, 16; n = 8 was refuted in 944 conflicts).  Can
the contradiction be read off the bounds, and why was the search not run?

## Finding 1: the `unknown` was not a search

The run stops after 11 conflicts with `:reason-unknown incomplete`, and no
exit in the solver's own solving path prints one.  Tagged return by return,
the exit is `finalize_qf_sat`: the unified bit-vector generation has
`has_pending_unlinked()`, and after eight rounds of it concedes.  The
generation opens for every quantifier-free, non-incremental goal; the
pending atoms, dumped, are *Boolean* equalities – the pairwise disequalities
of the `distinct` and its injective-map atoms `(= a (f x_i))`, over `Int`
and an uninterpreted sort.  `bv_check_eq` and `bv_check_neq` record an
assigned equality as pending whatever the sort of its sides, while the
embedded path they mirror (`bit_blast_bv_pair`) declines every non-bit-vector
pair; the link pass then stops at its first operand it cannot encode, links
nothing, the refinements re-record the atoms each round, and the gate gives
up on a goal with no bit-vector in it.

| input | base | gate fixed | gate fixed and Hall |
|---|---|---|---|
| n = 8 | `unsat`, 944 conflicts, 8,463 decisions | `unsat`, 944 conflicts | `unsat`, 0 conflicts, 0 decisions |
| n = 10 | `unknown`, 11 conflicts | `unsat`, 38,889 conflicts, 1.06 M decisions | `unsat`, 0, 0 |
| n = 12 | `unknown`, 15 conflicts | not in 120 s | `unsat`, 0, 0 |
| n = 16 | `unknown`, 6 conflicts | not in 120 s | `unsat`, 0, 0 |
| the control (x₇ in `[0, 7]`) | `sat` | `sat` | `sat`, model 0…9, valid in z3 |

The gate now records a pending atom only when both sides are bit-vectors.
n = 8 never reaches it: the SAT core refutes that goal over its domain and
exclusion clauses on its own.

## Finding 2: the rule

Every integer `distinct` registers its arguments when encoded.  Before the
search (`check_core_solving`, after the early routes), the comparison atoms
with a numeral on one side are read once: per argument the tightest lower
and upper bound and the atom stating it, a strict comparison moved to the
first integer it admits, a numeral on the left read reversed.  The intervals
are sorted by lower end; for each lower end `a` the intervals with `lo ≥ a`
are swept by upper end, and when `count` of them have `hi ≤ b` with
`count > b − a + 1` the members swept so far are the witness.  One clause
follows: the `distinct` negated, or any chosen bound atom negated.  It is
implied by the theory under every assignment, so it changes no verdict;
where the bounds and the `distinct` are asserted, unit propagation refutes
the goal at the root.

Three designs were weighed.  A conflict inside the theory manager's
combination step, over the propagation tracker's bounds
(`prop_bounds_of`), decided n = 10–16 in one conflict and n = 8 not at all:
that goal never produces a full assignment.  The tracker's bounds are also
one-atom bounds, the same atoms the constraint table holds, so the
solver-level clause loses nothing by reading them syntactically.  Ends are
the numerals' own (`BigInt`), exact past `i64`.

The unsat core names the `distinct` and the eight tight bounds, and neither
wide argument: `(b0 b1 b2 b3 b4 b5 b6 b7 d)`.

## What it costs

**On the corpus, nothing.**  The 751 cells of `QF_IDL`, `QF_UFIDL`, `QF_LIA`
and `QF_UFLIA` that mention `distinct`, 20 s, both arms back to back per
cell: no cell states bounds on a `distinct`'s arguments, and a probe in the
clause's emitter fired on none of the 751.  Every counter is identical where
both arms finish, except one cell (below).

**The gate fix on the same cells**: 746 of 751 keep their verdict.  Four
`QF_LIA/20210219-Dartagnan/ReachSafety-Loops` cells go `unknown → sat`
(`gcnr2008`, `terminator_01`, `trex02-2`, `trex01-1`; 9–14 s alone; models
validated in z3) – they are the same defect, on large `distinct`s whose
satisfiability the search had to find.  `mathsat/Hash/hash_sat_06_03` shifts
trajectory, `sat` on both arms, 6,051 → 6,983 conflicts, same wall time: with
the clause emitter disabled the counters are the shifted ones, so the shift
is the gate's – on `main` the cell ran a spurious pending-link round.
`hash_sat_06_10` flipped `sat → unknown` only at the 20 s cap under load;
alone, `sat` on both arms with identical counters.

**The standing gates** for a solving change:

| gate | result |
|---|---|
| differential, 270 cells, `--validate-models` | 188 solved, 0 disagreements, 0 invalid models (base `ea6c20fb` the same day: 189; the cells that moved are ~10 s cells timed out under three concurrent benchmarks) |
| perf gate (DIMACS), `GATE_CAP=60` | PASS, conflicts 1.000, decisions 1.000, every verdict identical |
| paired SMT probe, both standing sets | 25 cells, every verdict identical; geomean 0.9852; three `wisas` cells change counters with the gate fix (`xs_8_13` 0.83, `xs-10-18-2-2-5-3` 0.96, `xs_10_20` 1.12), same verdicts |

## Tests

`nixie-solver/tests/distinct_hall_intervals.rs`: the four originals; the
control with room to spare; a negated `distinct`; bounds under a guard left
false, then taken; strict, negative and reversed bounds; an unbounded
argument; exclusions inside and across the window; the clause retracted with
its scope and re-asserted; ends just above `2^100` and a window of `2^63`
values; the unsat core.  `nixie-solver/tests/unified_pending_bv_equality.rs`:
a large `distinct` refuted by the search (`unknown` on the base, 0.4 s
`unsat`), and one with room to spare.  Five unit tests pin the window sweep
and the integer ends.  The three pins that require `unsat` where the base
answered `unknown` fail on the tree without the fixes; the nine correctness
pins hold on both.

## Reproduction

```sh
python3 - > hall.smt2 <<'PY'
n = 10
print("(set-logic QF_LIA)")
for i in range(n): print(f"(declare-const x{i} Int)")
for i in range(n):
    h = n - 4 if i < n - 2 else n + 50
    print(f"(assert (and (<= 0 x{i}) (<= x{i} {h})))")
print("(assert (distinct", *(f"x{i}" for i in range(n)), "))(check-sat)")
PY
nixie --stats hall.smt2                     # unsat; conflicts=0 decisions=0
```
