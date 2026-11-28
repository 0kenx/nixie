# Extension points

**Scope.** The seams a contribution extends without touching the
orchestrator: a theory, a tactic, an explained user propagator and its
clients (CP globals, graphs, automata), the heap API, a proof format. Each
recipe below compiles as a doc-test in the crate it names; `just test-doc`
runs them, so the signatures are the code's.

## 1. A theory: `nixie_theories::Theory`

```rust
pub trait Theory: Send + Sync {
    fn id(&self) -> TheoryId;
    fn name(&self) -> &str;
    fn can_handle(&self, term: TermId) -> bool;
    fn assert_true(&mut self, term: TermId) -> Result<TheoryResult>;
    fn assert_false(&mut self, term: TermId) -> Result<TheoryResult>;
    fn check(&mut self) -> Result<TheoryResult>;
    fn push(&mut self);
    fn pop(&mut self);
    fn reset(&mut self);
    fn get_model(&self) -> Vec<(TermId, TermId)> { … }
}
```

1. `TheoryResult` is `Sat`, `Unsat(terms)` (the asserted terms that refute
   the assignment), `Propagate(pairs)` or `Unknown`. The built-in theory
   solvers of `nixie-theories` implement the trait.
2. A theory that integrates **through the trait alone** is registered
   with `Solver::register_theory(Box::new(…))` and nothing in the
   orchestrator changes for it: it is heard on every asserted term its
   `can_handle` accepts (`assert_true`/`assert_false`), scoped with the
   search (`push`/`pop`, and `reset` with `Solver::reset`), and checked at
   every final check (`check`, after the built-in theories' own). Its
   `Unsat` becomes a conflict clause over its terms through the path every
   theory's does; its `Unknown` makes the answer `unknown`, never a `sat`
   it did not give.
3. A theory that needs to **decide its own sort** – new `TermKind`s, a new
   sort, axioms, model construction – follows the pattern of the built-in
   ones: the sort and term kinds in `nixie-core` (`sort/`, `ast/term.rs`,
   the SMT-LIB parser under `smtlib/`), the solver behind `impl Theory` in
   `nixie-theories`, and its encoding into the SAT core and its final-check
   pass in `nixie-solver/src/solver/` (`encode/`, the `check_*.rs` passes).
4. The obligations of every theory solver are in
   [`theories.md`](theories.md) §1; the registry's are in
   [`solver.md`](solver.md) §5.

A complete theory in fifteen lines – an atom budget that makes the answer
`unknown` once the goal is larger than it will vouch for:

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

## 2. A tactic: `nixie_core::tactic::Tactic`

```rust
pub trait Tactic: Send + Sync {
    fn name(&self) -> &str;
    fn apply(&self, goal: &Goal) -> Result<TacticResult>;
    fn description(&self) -> &str { "" }
}
```

1. `Goal` holds the assertions as `TermId`s; `TacticResult` is
   `Solved(verdict)`, `SubGoals(goals)`, `NotApplicable` or `Failed(reason)`.
   The combinators `ThenTactic`, `OrElseTactic` and `RepeatTactic` compose
   tactics; the registry resolves a name ([`term-language.md`](term-language.md) §6).
2. A tactic never mutates the goal it is given; one that needs the term
   manager implements `ManagedTactic` (`apply_mut(&mut TermManager)`).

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

## 3. The explained user propagator

`Solver::register_user_propagator` installs a callback that the CDCL(T)
search consults as Boolean terms are fixed, with `push`/`pop` notifications;
every consequence it reports SHALL be explained by a clause over terms the
SAT core knows – an explanation the core can evaluate – and every conflict
it reports SHALL be such a clause. A propagator that cannot explain a
consequence does not report it. The propagator's state lives with the scope
it was registered in: it is notified of every `push` and `pop`.

## 4. CP global constraints: `nixie_theories::cp`

1. `CpModel` builds finite-domain variables from indicator Booleans
   (`variable(entries)`, `bind_integer` for an existing integer term), and
   posts `alldifferent`, `table`, `regular`, `circuit`, `cumulative` and
   `cumulative_optional`; `Solver::register_cp` installs the model. The
   indicators are ordinary Boolean variables the caller may assert;
   `check_encoding` and `check_model` re-check a model against the
   posted constraints.
2. Each constraint propagates through the user propagator with a checkable
   lemma: a domain lemma excludes one value with an explanation naming the
   indicators that forced it; a table lemma names the excluded tuples; a
   complete checked proof of infeasibility is a set of clauses over the
   indicators that the SAT core refutes.
3. This is a Rust API, not an SMT-LIB theory.

```rust
use nixie_core::ast::TermManager;
use nixie_solver::{Solver, SolverResult};
use nixie_theories::cp::CpModel;

let mut tm = TermManager::new();
let mut cp = CpModel::new(&tm);
let mut vars = Vec::new();
for name in ["x", "y", "z"] {
    let entries = (1..=3).map(|value| {
        let indicator = tm.mk_var(&format!("{name}={value}"), tm.sorts.bool_sort);
        (value.into(), indicator)
    }).collect();
    vars.push(cp.variable(entries, &mut tm)?);
}
cp.alldifferent(vars)?;
let mut solver = Solver::new();
solver.register_cp(cp, &mut tm)?;
assert_eq!(solver.check(&mut tm), SolverResult::Sat);
# Ok::<(), nixie_theories::cp::CpError>(())
```

## 5. Finite graphs and automata

1. `nixie_theories::graph::GraphModel` declares graphs over fixed finite
   vertex sets, edges as Booleans, and reified `reach` and `acyclic`
   constraints; `Solver::register_graph` installs it. Reachability and
   acyclicity propagate with explanations: a reachability consequence is
   explained by the path's edges, an acyclicity conflict by the cycle's.
   The model exposes its statements, its watches and its reach and
   acyclicity atoms, and a `check_lemma`/`check_model` pair a test can
   call on every explanation it receives.
2. `nixie_theories::fsm::FsmModel` declares guarded automata
   (`new_automaton`, `set_initial`, `add_accepting`, `add_transition`) and
   `accepts`/`accepts_named` atoms, lowered to the graph propagator through
   a product construction; `Solver::register_fsm` installs it, and the
   SMT-LIB commands of [`smtlib.md`](smtlib.md) §5 drive it from a script.
3. Both are Rust APIs plus, for the automata, a command surface; neither
   is a theory sort.

## 6. The heap API: `nixie_heap`

1. `HeapSolver` decides quantifier-free Boolean combinations of exact
   symbolic heaplets and linear integer arithmetic over a heap that is a
   finite partial map from nonzero integers to integers, with `0` the nil
   location, never allocated. The grammar:
   `H ::= emp | t |-> t | H * H`,
   `F ::= true | false | b | t = t | t ≤ t | H | ¬F | and(F…) | or(F…)`,
   with `t` a linear integer term; other connectives are written with
   `not`/`and`/`or`.
2. `Heaplet::{emp, points_to, star}` build a heaplet; `reify` turns it
   into a formula; `assert`, `push`, `pop`, `check`, `model`,
   `reason_unknown` are the solving calls. The API owns its term arena and
   its `Solver`, so a heap atom can never be checked as an unconstrained
   Boolean.
3. Soundness: the reduction to QF_LIA is exact for the fragment; a `sat`
   model is a concrete heap (a finite map) that satisfies every asserted
   heaplet, validated independently; a proof of `unsat` is a refutation of
   the reduction, and the API reports when its path produces no checkable
   proof. Fractional permissions are a separate extension with the same
   shape, not part of this API.
4. It is reachable as `nixie::solver::heap` and adds no SMT-LIB commands.

## 7. A proof format

A format is a variant of `nixie_proof::ProofFormat` (file extension and
display name) and the export is a free function `export_to_*`; there is no
formatter trait.

```rust
use nixie_proof::{Proof, ProofFormat, export_to_coq};

let proof = Proof::new();
let coq = export_to_coq(&proof);
assert_eq!(ProofFormat::Coq.extension(), "v");
assert!(coq.contains("Proof"));
```

## 8. An SMT-LIB command

An extension command is a variant of `nixie_core::smtlib::Command`, a
parse function in the parser's command table, a printer arm, and an
executor arm in `Context`; an unrecognized name stays
`Command::Unsupported` and is reported. The finite-automaton commands of
[`smtlib.md`](smtlib.md) §5 are the precedent.
