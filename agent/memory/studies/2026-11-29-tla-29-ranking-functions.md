# Issue #29 – step 6: unbounded liveness by a ranking function, each condition proved by `nixie-spacer`

Study – 2026-11-29, on `main` @ `3b9505b7` plus this landing, debug and
release builds; the counter, the rising counter and the shrinking set of
`nixie-tla-check::ranking`.

## The question

`--prove` (#48) answers the unbounded question by exhausting the state
space. For a model whose state space is not finite – an unpinned bound, a
set that grows – it ends at its budget. The issue's plan named the route
for those models: "unbounded liveness through `nixie-spacer` ranking
functions" (the TLA+ design's long-term section suggests ranking
functions too).

## What was built: `--prove=ranking`

The classical progress rule for `[](p => <> q)` under `WF_v(A)` or
`SF_v(A)` (Manna and Pnueli; *Specifying Systems*' `WF` rule for `~>`):
a ranking function `δ` into the naturals with, on every reachable step:

| | condition |
|---|---|
| V1 | `p ∧ ¬q => δ ≥ 0` |
| V2 | `p ∧ ¬q ∧ ⟨A⟩_v => δ' < δ` |
| V3 | `p ∧ ¬q ∧ ¬⟨A⟩_v => (p' ∨ q') ∧ δ' ≤ δ` |
| V4 | `p ∧ ¬q ∧ ⟨A⟩_v => p' ∨ q'` |
| V5 | `p ∧ ¬q => ENABLED ⟨A⟩_v` |

A behaviour that reaches `p` and never `q` stays pending (V3, V4), `A` is
enabled throughout (V5), the fairness takes it infinitely often, `δ` never
rises (V3) and descends each time (V2) below zero (V1): a contradiction.
The pending condition is `p ∧ ¬q` itself – the rule's simplest form, which
asks `p` to be stable until `q`; a `p` a helpful step leaves is refused by
name, not patched with a guessed stronger condition.

**Every condition is a safety property**, and each is handed to
`nixie-spacer` as a Horn clause system whose one predicate is the
invariant: `Init(x) => Inv(x)`, `Inv(x) ∧ Next(x, w, x') => Inv(x')`,
`Inv(x) ∧ Bad => false`. PDR finds the inductive invariant the condition
needs (`x ≤ N` behind V1 of `δ = N − x`); none is written or trusted.

Two shapes of system, because the engine's query rule makes its constraint
a **state fact** (so it may carry no variable of its own – see the two
engine findings below):

* *plain* – the state is `(x, c)`, the variables with the witnesses of
  `Init`'s existentials; a state condition (V1, V5, the frames'
  containment) is asked of it;
* *augmented* – the state is a step, `(x, x', w, c)`: the initial states
  are the first steps, a transition applies `Next` twice, and a step
  condition (V2–V4) is a state condition of it.

**V5** is about every successor. Where each disjunct of the action defines
its successor by equations – the shape every TLA+ action has – the
existential is eliminated by the one-point rule (`∃x': x' = f(x) ∧ R(x,
x')` is `R(x, f(x))`, applied through a disjunction), and the condition is
quantifier-free; otherwise the bad state carries `∀x', w: ¬⟨A⟩_v` as one
quantifier for the SMT solver to decide or not.

**The frames' containment is a condition too**: `v ⊄ U_v` reachable is a
bad state of each system, asked once for every reachable state – the
obligation `--paranoid` asks of concrete states, proved of all of them, or
`Unknown`.

**The function** is searched over linear combinations of the integer state
variables, the integer `CONSTANT`s and the cardinalities of the set-valued
variables and constants: coefficients in `−2..=2`, at most three nonzero,
simplest first, at most 96 candidates. The helpful action is every assumed
instance's step at once, then each instance on its own.

## Measured

Debug profile, well under a second each:

| model | property | fairness | result |
|---|---|---|---|
| a counter to an unpinned `N ≥ 0` | `[](x < N => <> (x = N))` | `WF_x(Next)` | **`ProvedByRanking { function: "N - x" }`**, 70 ms through the CLI |
| the same | `[]<>(x = N)`, `<>(x = N)` | `WF_x(Next)` | proved, `N - x` |
| the same | the same | none | `Unknown`: "the proof needs a fairness assumption" |
| the same | `[](x < N => <> (x = 0))` | `WF_x(Next)` | `Unknown`: a helpful step leaves the property neither pending nor satisfied |
| a counter with no bound | `[]<>(x = 0)` | `WF_x(Next)` | `Unknown`: none of the 4 candidates satisfies the rule (the last: a helpful step does not lower `2*x`) |
| a set shrinking by one member | `[]<>(todo = {})` | `WF_todo(Next)` | `Unknown`: whether `todo` stays within its frame's universe is undecided – the set solver on `todo ⊆ {1, 2, 3}` through `set.minus` with lemmas around (#49/#50's shape) |

Through the CLI, `--prove=states` on the counter with `--max-states=50`
is `Unknown` (exit 255), as the issue says of the explicit proof; the
parity harness is unaffected (`--prove=ranking` is Nixie-only).

## Two findings in `nixie-spacer`, both wrong answers, both fixed

1. **An argument passed unchanged from a rule's body to its head was two
   variables.** `find_predecessor` mapped the body's arguments onto the
   canonical current variables and then moved the bad state onto the rule's
   own *names*; `Inv(x, n) ∧ x < n ∧ x' = x + 1 ⇒ Inv(x', n)` from
   `x = 0 ∧ n ≥ 0`, query `x > n`, answered `Unsafe` with a "counterexample"
   from `x = 0, n = 1` – through an unconstrained `n` – and `is_lemma_inductive`
   read the same two apart, so no lemma over `n` was inductive (412 s on one
   shape). Every rigid `CONSTANT` of a TLA+ model is such an argument.
2. **A query or init rule with a variable of its own answered `Safe` on an
   unsafe system.** The constraint becomes a state fact (`F_0`, the blocked
   bad state) and the variable dangles in it as one constant shared by every
   lemma: `Inv(x) ∧ x' = x + 1 ∧ x' > 3 → false` over `x = 0 → Inv(x)`,
   `Inv(x) ∧ x' = x + 1 → Inv(x')`, answered `Safe`, learning
   `¬(x' = x + 1 ∧ x' > 3)`. Such a rule is now outside the engine's
   fragment (`Unknown`), which is why the step conditions above go through
   the augmented system rather than a query with a successor in it.

Each is pinned by tests in `pdr::tests`; `nixie-spacer`'s 199 lib tests pass.

## Gates

* `nixie-tla-check::ranking` (7 tests) and two CLI tests
  (`a_ranking_function_proof_is_exit_0_and_names_the_function`,
  `prove_takes_states_or_ranking`).
* The TLA crates' suites, workspace clippy, rustfmt and rustdoc; the
  generated architecture page (`just doc-gate`) for the new dependency
  edge.

## What it does not do

* A property outside `[](p => <> q)`, `[]<>q`, `<>q`; `<>[]q` needs a
  stability argument the rule does not make.
* A `p` a helpful or non-helpful step leaves without reaching `q`: the
  rule's simplest form, with the pending condition `p ∧ ¬q` – a stronger
  "helpful" predicate is a synthesis this does not attempt.
* A function outside the linear family with coefficients in `−2..=2` and
  three terms: the election example of #48 (`<>(chosen = Node)` under a
  `WF` per process) needs `|Node| − |chosen|`, and `Node` is a substituted
  literal the encoder gives no term; the candidates are `|chosen|` alone.
* Set theory the SMT solver does not decide: the shrinking set's conditions
  are stated and refused, not proved.
* It finds no counterexample: a false property is `Unknown` here, and the
  bounded search or `--prove` finds its lasso.
