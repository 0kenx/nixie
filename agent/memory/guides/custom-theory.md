> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Tutorial: a custom theory, tactic or propagator

The contracts are in [`spec/system/extension-points.md`](../../../spec/system/extension-points.md);
every snippet here is one of its doc-tests, so it compiles. This page adds
the path: what to reach for, in which order, and how to test it.

## 1. Choose the seam

| You want to | Reach for |
|---|---|
| constrain the terms the solver already has, with your own reasoning | `impl Theory` + `Solver::register_theory` |
| transform a goal before the search | `impl Tactic` (+ `ManagedTactic` for the manager) and the registry |
| finite-domain, graph or automaton constraints with explanations | the explained user propagator: `CpModel`, `GraphModel`, `FsmModel` |
| a new sort with its own terms, axioms and model values | the full pattern of the built-in theories (§4) |
| separation-logic heaplets | `nixie_heap::HeapSolver` – no SMT-LIB surface |
| a new proof format | a `ProofFormat` variant and an `export_to_*` function |

## 2. A theory in fifteen lines

```rust
use nixie_core::ast::{TermId, TermManager};
use nixie_solver::{Solver, SolverResult};
use nixie_theories::{Theory, TheoryCheckResult, TheoryId};

struct AtomBudget { max: usize, shown: Vec<TermId>, marks: Vec<usize> }

impl Theory for AtomBudget {
    fn id(&self) -> TheoryId { TheoryId::Bool }
    fn name(&self) -> &str { "atom-budget" }
    fn can_handle(&self, _term: TermId) -> bool { true }
    fn assert_true(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
        self.shown.push(term);
        Ok(TheoryCheckResult::Sat)
    }
    fn assert_false(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
        self.shown.push(term);
        Ok(TheoryCheckResult::Sat)
    }
    fn check(&mut self) -> nixie_core::Result<TheoryCheckResult> {
        Ok(if self.shown.len() > self.max {
            TheoryCheckResult::Unknown // never a `Sat` it cannot back
        } else {
            TheoryCheckResult::Sat
        })
    }
    fn push(&mut self) { self.marks.push(self.shown.len()); }
    fn pop(&mut self) {
        if let Some(mark) = self.marks.pop() { self.shown.truncate(mark); }
    }
    fn reset(&mut self) { self.shown.clear(); self.marks.clear(); }
}

let mut solver = Solver::new();
solver.register_theory(Box::new(AtomBudget { max: 0, shown: Vec::new(), marks: Vec::new() }));
let mut manager = TermManager::new();
let x = manager.mk_var("x", manager.sorts.int_sort);
solver.assert(manager.mk_gt(x, manager.mk_int(0)), &mut manager);
assert_eq!(solver.check(&mut manager), SolverResult::Unknown);
```

What the solver does for a registered theory: it is heard on every asserted
term its `can_handle` accepts, pushed and popped with the search, reset
with `Solver::reset`, and checked at every final check after the built-in
theories. An `Unsat(terms)` becomes a conflict clause over those terms; a
`Propagate(pairs)` becomes clauses with those explanations; an `Unknown`
makes the answer `unknown`.

The two obligations that matter: a refutation is exact, and every
explanation is a set of asserted terms the SAT core can evaluate.

## 3. A tactic

```rust
use nixie_core::ast::{TermId, TermManager};
use nixie_core::error::Result;
use nixie_core::tactic::{Goal, Tactic, TacticResult};

struct DropFalse;

impl Tactic for DropFalse {
    fn name(&self) -> &str { "drop-false" }
    fn apply(&self, goal: &Goal) -> Result<TacticResult> {
        if goal.assertions.is_empty() {
            return Ok(TacticResult::NotApplicable);
        }
        Ok(TacticResult::SubGoals(vec![Goal::new(goal.assertions.clone())]))
    }
}

let mut tm = TermManager::new();
let p: TermId = tm.mk_var("p", tm.sorts.bool_sort);
match DropFalse.apply(&Goal::new(vec![p])).expect("the tactic applies") {
    TacticResult::SubGoals(subgoals) => assert_eq!(subgoals[0].assertions, vec![p]),
    other => panic!("expected one sub-goal, got {other:?}"),
}
```

The built-ins are listed by `default_registry().names()` and
`managed_names()`; a tactic that needs the manager implements
`ManagedTactic` (`apply_mut(&mut TermManager)`). Register a new one under a
name with `register`/`register_managed`.

## 4. The full pattern: a new sort

When the reasoning needs terms of its own – a new sort, new function
symbols, axioms and model values – the shape is the one the built-in
theories have:

1. **The sort and the term kinds** in `nixie-core`: `sort/` (a `SortKind`
   variant, interned on its parameters), `ast/term.rs` (`TermKind`
   variants with their arity and sort rules), the SMT-LIB parser and the
   printer (`smtlib/`), the rewriter's constant rules (`rewrite/`), and the
   `ModelValue` variant if the value language should print it.
2. **The solver** in `nixie-theories` behind `impl Theory`, with its
   `check`, explanations and scope discipline.
3. **The encoding and the final-check pass** in `nixie-solver/src/solver/`:
   `encode/` for how the atoms become SAT variables, a `check_*.rs` pass
   for the goal-shape dispatch, and the model construction for the sort.
4. **The logic contract**: the registry entry of the logic that permits the
   sort, if it is a closed one.

The finite-field theory is the worked example to read end to end:
[`finite-fields.md`](finite-fields.md).

## 5. The explained user propagator

`Solver::register_user_propagator` installs a callback consulted as Boolean
terms are fixed; every consequence and conflict it reports is a clause over
terms the SAT core knows. `CpModel`, `GraphModel` and `FsmModel` are the
three clients to copy from: [`cp-constraints.md`](cp-constraints.md),
[`graph-constraints.md`](graph-constraints.md),
[`fsm-constraints.md`](fsm-constraints.md).

## 6. Testing a theory

1. A unit test of `check` on asserted term lists: every `Unsat` returns the
   refuting terms; every `Propagate` an explanation that is itself
   inconsistent without the propagated literal.
2. A solver-level test: `register_theory`, assert a goal in the fragment,
   and pin the verdict – both directions (`sat` with a validated model,
   `unsat` with a core when named).
3. A scope test: `push`, assert, `pop`, `check` – the theory's state after
   the pop is the state before the push.
4. An oracle test against a brute-force evaluator on small instances, and
   a planted-witness fuzz target when the sort has a finite carrier.
5. If the theory contributes model values, a test that the model prints
   and re-parses (`Printer::print_term` → `parse_term`) to the same value.
