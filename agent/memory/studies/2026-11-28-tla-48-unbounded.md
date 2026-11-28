# Issue #48 – unbounded liveness for finite-state models: an explicit state graph and a fair-cycle search

## The question

`--temporal` finds a violating lasso within a bound, and a passing bound says
"no lasso of k steps or fewer violates P" – never that P holds. To
establish a liveness property, something must cover executions of arbitrary
length. The issue asks for a proof result distinct from bounded success and
`Unknown`, a sound completeness argument before any unbounded result is
reported, and a demonstration: a finite-state response property proved
under its stated fairness assumptions, and a variant with a reachable fair
loop that violates it, the witness checked against the configured
transition and fairness semantics.

## What was built: `--prove`

For a model whose reachable states are finite, the unbounded question has a
finite answer, and this finds it:

1. **The graph** (`enumerate_initial`, `enumerate_successors`). Every
   reachable state is enumerated through the solver: `Init` and the
   configuration's `CONSTRAINT`s asserted, a state read back, that state
   ruled out (`\/_v v # value`, the value a kernel literal encoded at the
   step), the next model read, until `Unsat`; then the successors of each
   state the same way, with the state pinned into the transition relation
   (`pin_unprimed`, as #47 pins a state into an action). The transition
   relation is the lasso's own first conjunct – `Next \/ UNCHANGED v`,
   already skolemized by the checker's prepare, so the witnesses are the
   declared ones – and the witnesses of each step are kept with the edge,
   for the evaluator. The `Unsat` ending each round is the proof that the
   list is complete.
2. **Fairness, concretely** (`fairness_facts`). Per instance: *assumed*
   per state (the guards, by the evaluator), *enabled* per state (the
   solver: the step `⟨A⟩_v` pinned into the state, a next state free),
   *taken* per edge (the evaluator on the step). Where the step is a
   subaction of `Next`, enabledness is exactly "some successor takes it",
   so the two readings are cross-checked; where they disagree the proof is
   `Unknown`, never a verdict. A step enabled through a next state that is
   not a successor is legitimate (`ENABLED` is a statement about the action
   alone), and the subaction query tells that case from a disagreement.
3. **The search** (`product`, `reachable`, `components`, `assemble`). A
   lasso violating P has, on its cycle, a tableau valuation that is
   *canonical*: every `[]` node the conjunction and every `<>` node the
   disjunction of its operand over the cycle – constant around it (the
   greatest and the least fixpoint of the recurrences on a closed walk).
   For each guess `b` of the temporal nodes' cycle values, a cycle under
   that guess is a closed walk in a product graph whose positions are
   `(state, b)` and whose edges satisfy the recurrences; it must **visit**
   a witness for each `[]` guessed false and each `<>` guessed true (that
   is what makes the fixpoint canonical – the recurrences alone admit the
   other fixpoint), and satisfy each fairness instance on the cycle:
   `WF` – some cycle state does not enable it, or some cycle step takes it;
   `SF` – some cycle step takes it, or no cycle state enables it (the
   search enumerates, for the strong instances, the restriction of the
   graph to the states that do not enable them, and looks for a cycle in
   what is left). A strongly connected component of the product containing
   all the witnesses and reachable from an initial position where P's root
   is false hosts such a walk – strong connectivity gives the paths between
   the witnesses; the walk is read off the graph, the shortest one
   (prefix, then cycle) among the qualifying components reported.
4. **Verification** (`verify_explicit`). The candidate is replayed by the
   evaluator (`Init`, every step including the closing one, the
   constraints), P is evaluated on the lasso by an independent
   suffix-semantics evaluator (`lasso_value`), and the fairness is examined
   exactly as #47 examines a bounded candidate (`fairness::examine`: taken
   by the evaluator, enabled by the solver). A candidate that fails any of
   it is `Unknown` with the reason – the search's tableau and the
   evaluators disagreeing is a defect to chase, not a verdict to report.

`Outcome::Proved { states }` is the result: P holds of every behaviour. The
CLI prints `proved: …` and `The outcome is: NoError (PROVED: …)`; a fair
violating lasso found is a counterexample like any other (exit 12,
replayed, ITF with its `loop` field).

## Soundness and completeness

**A reported lasso violates P and is fair**: it is replayed and examined by
the same machinery a bounded counterexample is, plus the independent lasso
evaluator.

**`Proved` means what it says**, given four things the proof rests on:

* *The state space is finite and completely enumerated*: the `Unsat` ending
  each enumeration round proves no state is missing. An over-approximating
  encoding can only add states and edges, which a proof tolerates (more
  behaviours, never fewer).
* *The transition relation is exact on the concrete states*: it is the
  lasso's own term, skolemized (satisfiability-exact), with the state
  pinned by literals. The one approximation a quantifier could carry – a
  `\A x \in v` instantiated over a frame universe that missed a member – is
  excluded by asking the containment obligation of every enumerated state
  (`probe_frames`, the `--paranoid` probe on concrete states): `Sat` or
  `Unknown` refuses the proof.
* *The fairness facts are right*: enabledness is the solver's `ENABLED`
  with the state pinned, cross-checked against the explicit successors
  wherever the action is a subaction of `Next`; a disagreement is `Unknown`.
* *Every assumption encoded and every configuration line applied*: a
  dropped assumption or an unapplied line is refused up front
  (`dropped_setup`, `unapplied_config`).

**Completeness** – a violating fair lasso is found: let σ be one, with
cycle C. Its canonical valuation gives a guess `b` under which C is a
closed walk in the product (`fwd[e][b].prev == b` on every edge, since the
recurrences hold for the canonical values), visiting a witness for every
obligation (canonical: a `[]` false on C has its operand false somewhere on
C; a `<>` true has it true somewhere), satisfying every instance by the
fairness rules above, and its prefix is a product path from an initial
position with P's root false. C's nodes lie in one strongly connected
component of the (restricted) product at `b`; that component passes every
test and is reachable; the search reports a lasso from it. The fragment is
`[]`, `<>` and the propositional connectives over state and action leaves
– the tableau's; a property outside it was already declined by the lasso
encoding.

## What it refuses, by name

* A state space past `--max-states` (default 10 000): `Unknown`, with the
  count. An unbounded variable (`Int` a specification never pins)
  enumerates forever and ends here.
* A value with no literal form (cannot be ruled out or pinned), a variable
  the encoding left unconstrained ("not constrained at step k; the state it
  denotes is not one value").
* A property with more than 10 temporal nodes (the product is exponential
  in them).
* An undecided enumeration query; a frame obligation that is `Sat` or
  `Unknown` on some state; a fairness fact the solver and the evaluator
  disagree on; a candidate that does not verify.

## Measured

`nixie-tla-check::unbounded` (10 tests) and three CLI tests, all in the
debug profile in well under a second each on the four-state election model
and the two-state toggles:

* **Proved under fairness**: two processes elect themselves one per step
  under `\A self \in Node : WF_chosen(Step(self))`; `<>(chosen = Node)` is
  `Proved { states: 4 }`. Without the assumption the stuttering loop in the
  first state is the counterexample (`Violation`, replayed, loop stutters).
* **A fair violating loop**: `[](chosen # {})` is false at the first state
  of every behaviour; the proof finds the lasso that elects both and then
  stutters – the only fair place to stutter under the `WF` – two steps in,
  replayed, its last state `{n1, n2}`.
* **Strong fairness as a restriction**: under `SF_x(Step)` with `Step`
  enabled only at `x = 0`, the only fair cycles stay at 1, and
  `<>[](x = 1)` is `Proved { states: 2 }`; without the assumption the
  stuttering loop at 0 violates it.
* **The canonical fixpoint**: `[]<>(x = 1)` on the toggle is violated by
  the stuttering loop in `x = 0` and proved under `WF_x(Next)`; `<>(x = 2)`
  is violated by the first state's stutter while `[](x < 2)` is proved –
  the guess `<>` false needs no witness, the guess `[]` true needs its
  operand on every edge.
* **The budget**: five states for a twenty-one-state model is `Unknown`,
  naming the budget; an unbounded variable is a set-up error or `Unknown`
  naming it.
* **`--no-stutter`**: the same proof over `Next` alone, the same count.

The bounded answer is unchanged beside it: `check(3)` on the same checker
says `NoViolationWithin(3)` where `prove` says `Proved`.

## Gates

* `nixie-tla-check`: 749 tests, 748 pass; `bmc::a_pluscal_bound_the_spec_
  cannot_exceed_holds` times out as it does on `main` before this change
  (pre-existing, under the machine's load).
* Workspace clippy, rustfmt and rustdoc on the three TLA crates.
* The parity harness is unaffected: `--prove` is Nixie-only and no corpus
  cell passes it.
