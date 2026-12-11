# Study: the false refutation of `FunExcept1` – an arrangement atom refuted by two bounds and learned with one (issue #206)

**Study** – 2026-12-11, `main` @ `b9437e5b` before. The question was left
by `2026-12-10-relevancy-in-the-checker.md` §2: under the relevancy arm
(`NIXIE_SAT_RELEVANCY=2`), with the witness storm that `b210d23f` since
removed, the checker's persistent solver *proved* `Unsat` for
`FunExcept1.tla`'s four-step successor query – "a reachable state after 4
step(s) has no successor" – where the plain search answers `sat`. Every
clause the storm minted is valid; which step turned a valid set into a
false one was not known.

## 1. The reproduction

`outputs/perf-rel-2026-12-10/nixie-tla-rel3 check --inv=Sanity
FunExcept1.tla`, the first arm build: the deadlock in 71–78 s, in a clean
environment (`env -i`). The same query dumped (`dl_j4.smt2`) and replayed
from a fresh solver hangs under the arm, raw or through the context: the
reproduction is the checker's own – the scan's solver, with the queries of
steps 0 to 3 behind it and the storm's clauses inside and around each push
scope. So the solver was audited where it stood, at the verdict.

## 2. The audit: the solver's live data, re-checked by z3

A scratch build (never committed; §9 says how to re-create it) writes, at
every `Unsat` a `check` returns under `NIXIE_AUDIT_UNSAT=<dir>`:

* every level-0 assignment with its reason – an asserted unit, a clause
  id, or a theory propagation – in trail order;
* every live binary implication edge with its clause id and the arena's
  `(learned, deleted)` verdict;
* every live arena clause with its id and learned flag;
* the variable-to-term map, each term in SMT-LIB, with a declaration for
  every free name in it.

The z3 on this machine (4.16.0) has no finite-set theory, so sets are
spelled as arrays over `Bool` (`set.member` is `select`, a union is
`(_ map or)`, a singleton a `store` over a constant array); everything
else is as printed.

Two readings of that data were wrong before the third was right, and both
are worth a line:

* an edge `x → y` of the binary implication graph is the clause `¬x ∨ y`,
  not `x ∨ y`. Read as clauses the graph "refuted" the roots on its own;
* the asserted units are not among the arena clauses. `add_clause` keeps a
  unit as a level-0 *decision* on the trail and nowhere else; the roots of
  a query are the binary clauses, the original arena clauses **and** the
  units whose reason is that decision.

## 3. What the data said

At the false verdict: 449 329 variables, 136 943 with a term; 100 771
level-0 units (53 378 asserted, 47 393 propagated by clauses, none by a
theory); 748 125 clause records (279 670 edges, 468 454 arena clauses of
which 8 221 learned).

| set | z3 |
|---|---|
| binary clauses + original clauses + definitions | `sat` (28 s) |
| + the learned clauses | `sat` |
| + the level-0 units | **`unsat` (4 s)** |
| the units alone | `sat` |

So the base-level assignment contradicts the base-level clauses. The unsat
core z3 named over (binary + original + asserted units) has some forty members
and walks down to two units over one witness `w26`:
`¬(< 1 w26)` and `(= 6 w26)`, with the clause `(< 1 w26) ∨ ¬(= 6 w26)`
between them. Each unit is propagated at level 0 by a learned clause that
needs two more level-0 facts, `(= 1 w74)` and `¬(< w74 w26)`, and the
second of those is propagated by a learned *binary*, clause 1513578:
`¬(= 1 w74) ∨ ¬(< w74 w26)` – "if `w74 = 1` then `w26 ≤ 1`". Nothing
entails it.

Clauses are numbered in creation order, and a prefix of valid clauses over
a satisfiable base stays satisfiable: a bisection on the clause id (21 z3
calls over the 468 454 ids) finds the first clause whose addition makes
the base data inconsistent. It is **1423648, learned, binary**:
`(> 1 w) ∨ ¬(< w w')`, `w` the witness of the pair `39!131`, `w'` of
`3!26`. The base data without it is satisfiable together with its
negation.

## 4. How it was learned

A second capture, at the learner: the conflict clause that produced it had
exactly its two literals, and both were decisions – `¬(> 1 w)` (so
`w ≥ 1`) at decision level 252, `(< w w')` at 251. It was a *theory*
conflict: `TheoryManager::conflict_from_terms` was handed two terms, those
two, with no derived reason behind either.

The caller was found without symbols: `#[track_caller]` on
`conflict_from_terms` and `std::panic::Location::caller()` in the capture.
It is `pin_propagation.rs`, the branch "an atom already assigned the other
way" of `derive_bound_propagations` – issue #50's channel, armed for every
problem with a set or a bag term.

## 5. The defect

```rust
if self.is_level_assigned(v) {
    if self.assigned_pol_of(v) == Some(!holds) {
        let mut terms: Vec<TermId> = Vec::new();
        for bound in [&lower, &upper].into_iter().flatten() {
            terms.push(bound.1);          // `x`'s bounds alone
        }
        terms.push(self.term_for_var(v)); // the atom
        return Some(self.conflict_from_terms(&terms));
    }
    continue;
}
…
props.push((if holds { Lit::pos(v) } else { Lit::neg(v) }, atom_reason));
```

The atom `(< w w')` is in the pin index of both its witnesses. A bound on
`w` re-evaluates it against the box of **both** – `w`'s `[1, ∞)` and `w'`'s
`(−∞, 1]` – and decides it false. The propagation right below carries the
full reason (`atom_reason`: `x`'s bounds and the other witness's); the
conflict above cited `x`'s bounds and the atom. `w ≥ 1` refutes `(< w w')`
only together with `w'`'s bound, and a clause learned without it is one
the theory does not entail. The module's contract – "a conflict is the
empty clause over such atoms" – was true of the propagation and false of
the conflict.

The fix is the propagation's own clause: `¬B₁ ∨ … ∨ ¬Bₘ ∨ A`, every
bounding atom cited.

```rust
let mut lits: SmallVec<[Lit; 8]> = atom_reason.iter().map(|l| l.negate()).collect();
lits.push(if holds { Lit::pos(v) } else { Lit::neg(v) });
return Some(TheoryCheckResult::Conflict(lits));
```

Test: `nixie-solver/src/solver/theory_manager/pin_propagation_tests.rs`,
a bare `TheoryManager` over a set-bearing problem, two witnesses, the
arrangement atom assigned at a decision level, `(< w' 1)` (so `w' ≤ 0`),
then `(< w 1)` the other way (so `w ≥ 1`). The clause must be
`(< w 1) ∨ ¬(< w' 1) ∨ ¬(< w w')`; without the fix it is
`(< w 1) ∨ ¬(< w w')`. A second test leaves `w'` unbounded and expects
nothing learned.

## 6. Where it shows on the plain search

The tree has `NIXIE_THEORY_CONFLICT_DUMP=<n>`: every conflict through
`conflict_from_terms` is written as a `QF_LIA` check, each antecedent with
its current polarity. With the old code, the plain search, 100 s per cell:

| cell | dumped conflicts | expressible | invalid (z3 `sat`) | fixed: invalid |
|---|---|---|---|---|
| `pr.tla` (`8410e7037f`) | 1 673 | 934 | **578** | 0 of 260 |
| `FunExcept1.tla` (`2e9e08a7fc`) | 4 575 | 264 | **152** | 0 of 136 |
| `mis.tla` (`9ef66ccca9`) | 5 000 | 256 | **16** | 0 of 186 |

In a 60-second pass over the 80 set-bearing cells of the corpus that the
cell preparation runs (90 ranked, 54 184 conflicts dumped), these three are
the ones with an invalid conflict: 647 among 11 239 expressible. None has
produced a wrong verdict there – `pr.tla` and `FunExcept1` time out, `mis.tla`
answers `unknown` – but each invalid clause prunes models the
specification has, and the clause set of a long run is where a false
verdict comes from.

"Expressible" is the dump's limit, not the check's: the dump prints a term
it cannot name as `(_term TermId(6))` and declares a reserved name with a
raw backslash, so 28–100 % of a cell's files are unparseable as written
(the check above sanitizes the declarations and skips the rest). The conflicts
over witnesses alone – the shape this defect produces – are all
expressible.

## 7. Why the storm and the arm

The storm minted an extensionality witness for every set equality the
search had left unassigned. Most of those equalities hold in every model,
so their witnesses were free integers by the thousand, and between every
two of them the arrangement atoms (`(< w w')`, `(= w w')`, `(< 1 w)`, …)
followed with their trichotomies. The arm decides an atom that is in no
clause yet and stops with a partial assignment: an arrangement atom is
decided long before the bounds that decide it arrive. When they do, the
channel above refuted it with half its reason, and the search learned
`B → ¬A` per refutation. Thousands of such clauses later the base level
held `w26 ≤ 1` and `w26 = 6` at once, and the scan read a deadlock.

After the fix, the same run (arm + storm, the kept storm switch of the
scratch build) does not refute: it runs past 240 s undecided, and of its
6 742 dumped conflicts the 123 expressible ones are all valid. Under the
arm alone (`FunExcept1`, no storm): `unknown` in under a second, 5
conflicts, all valid, before and after.

## 8. Gates

* `nixie-solver` lib and integration, knob off: 2 697 pass, one timeout
  under the load (`bv_odd_width_blast_differential`, as on `main`).
* `nixie-tla` and `nixie-tla-check`: 733 pass, 1 skipped.
* clippy (`-D warnings --force-warn clippy::expect_used --force-warn
  clippy::panic`) and rustfmt clean on the three files touched.
* The 253-cell parity and the z3 differential on the fix: recorded in the
  handoff.

## 9. The audit, re-created

Nothing of it is in the tree. What it took:

* `nixie-sat`'s `Solver`: a dump method over `trail.assignments()` (units
  by `trail.level`, reasons by `trail.reason`), `binary_graph.get(lit)`
  (each edge's clause id, the arena's learned/deleted flag) and
  `clauses.iter_ids()`.
* `nixie-solver`'s `Solver::check`: a wrapper that, on `Unsat`, writes the
  dump and `atoms.var_to_term` as SMT-LIB with `TermManager::free_vars`
  declarations; `record_lemma` logging every theory explanation as it is
  handed over.
* Offline: the set-to-array rewrite, the unsat core over named assertions,
  the bisection on clause ids, the antecedent walk from a unit through
  `Reason::Propagation` clauses.
* The capture at the learner – `NIXIE_AUDIT_LEARN="a,b"`: the antecedent
  closure of any conflict whose literals touch either – and
  `#[track_caller]` on the seam. The first would have been enough with the
  theory-conflict dump, had that dump been able to print its terms.

The shorter road, next time: `NIXIE_THEORY_CONFLICT_DUMP` and z3 on the
files, then `#[track_caller]` on `conflict_from_terms`.
