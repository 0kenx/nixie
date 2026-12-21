# The explicit search against TLC: an argument is read once, and `@` reads the accumulator by name

> **Study** – 2026-12-20, the session after [the comparison with
> TLC](2026-12-20-explicit-perf.md): `perf/tla-explicit-bindings` on `main`
> after #268 (its merge), one commit. Inputs: the private corpus of #227 at
> one commit of its tree (621 configurations and their 1,799 mutants; the
> tree moves daily, so one snapshot was taken and every build ran on it),
> TLC 2.19 from the nix store. The machine was shared throughout – a load
> average of 35 to 40 on 20 cores, 8 of them P-cores – so instruction
> counts (`perf stat`, deterministic) decided every change, and the
> wall-clock numbers at the end are indicative. Both builds without LTO,
> in target directories of their own.

## The question

[The study before](2026-12-20-explicit-perf.md) left the record-heavy
family at 6.2 times TLC's wall on eight threads and diagnosed reference
counting: 64 % of eight threads' cycles in `Value`'s clone and drop. The
overlay had taken the records out of the count; what stayed was the
functions and the reads of variables. The control experiment said eight
one-thread processes ran at full speed side by side where one process with
eight threads did not, so the limit was sharing.

Before touching `Value`, the counters were read again, by phase and by
node (`/tmp/nx/instrument.patch`, since removed): on a cell of 2,000
states and 20,376 generated, 1.047 billion interpreter steps, **89 % of
them in the generation of successors**, and all 182 M `EXCEPT`
evaluations there. One chain, a task's end, was entered 2.9 M times; its
first `EXCEPT` was evaluated **41 M times, fourteen per entry**, and the
literals and applications around it in the same proportion. The cause is in the lowering, not the values:

- an operator application is inlined by re-lowering the body with its
  parameters bound to the lowered *arguments*: an operator taking
  `[s EXCEPT …]` and reading its parameter ten times evaluates the
  `EXCEPT` ten times – where TLC, which evaluates an argument once, reads
  a variable;
- `@` in the `k`-th update of `[f EXCEPT !.a = e₁, !.b = e₂]` is bound to
  the function after the updates before it, *as a term*: the updates
  replayed. Each read of an `@` evaluates them again; an update reading
  `@` twice, twice; a chain of `k` updates with an `@` in each is
  quadratic before the operator arguments multiply it further.

Reference counting was the diagnosis; re-evaluation was the cause, and
the atomics its symptom. Binding two operators' chains through `LET`s in
a copy of the model – what TLC's call-by-value does for free – took the
cell from 433 G to 62 G instructions with the same 2,000 states. The
fix belongs in the lowering.

## What landed

**An operator's argument is read once.** With the bindings kept
(`Lowerer::with_let_bindings`, the explicit engine's mode), an argument
that the body reads, whose evaluation allocates, branches or iterates
(`lower::is_a_read`), and that is a value for certain or mentions no `'`
(`lower::is_a_value`), is bound as a `LET` the body forces on its first
read (`Frame::WrapLets`), not spliced into the body at every read of the
parameter. Three exclusions, each found by a cell:

- *a read, or arithmetic over reads*, is spliced in: `k.st[t]`, `x + 1`,
  a handful of steps wherever they stand, less than a binding costs. The
  first draft bound every compound argument and added 16 % to the steps
  of the invariants on the record-heavy cell, and 10 to 20 % to a dozen
  cells that had no chain to save;
- *an argument the body never reads* is not bound: the corpus's "table"
  operators carry switch parameters (a `Given` of three that returns the
  second), each a binding never forced and paid for its entry; and the
  reduction's analyser, which walks a `LET`'s definition, read the unused
  argument's variables into "what the invariant reads", and the invariants
  were kept by a looser key (one cell: 11,252 kept became 7,187);
- *a formula that mentions `'`* is an action, and is spliced in: the
  successor enumeration walks an action's conjuncts, disjuncts,
  quantifiers and equations by their shape to find what assigns what, and
  one bound as a `LET` is read as a single guard before the variables it
  assigns are assigned. Nine cells of one family went from `NoError` to
  `Unknown` – `ENABLED` of a fairness step refused, "a conjunct reads
  `cdone'` before the action assigns it" – until the rule kept actions
  inlined. A value that mentions `'` – `s[Says(Tightest(s, o, l))]` with
  `s` a successor – is bound, and is where a cell whose properties read
  such a chain went from 302 G to 9 G.

**`@` reads the accumulator by name.** An `EXCEPT` with an `@` in any
update is built as `LET a₀ == f IN LET a₁ == [a₀ EXCEPT !.p₁ = v₁] IN …
[aₙ₋₁ EXCEPT !.pₙ = vₙ]`, the `@` of the `k`-th update reading `aₖ`
(`build_except_lets`); as nested updates with `@` a replayed term, the
updates before an `@` were evaluated again at each read of it. Without the
bindings (the encoder declines a `LET`), the nested form as before.

**A `LET` evaluated as a value is kept whatever it reads.** The `Let` arm
kept a binding only when its definition mentioned no `'`, a rule that
belonged to the enumeration's own bindings (`bind_lazy`), which scope the
branching that assigns the successor: a `LET` in a value position scopes
one evaluation, in which the successor is fixed. Keeping primed bindings
took the cell with the chain through a primed argument from 540 G to
9 G; and `path()` no longer forces a binding that will not be kept (it
forced it, then the general path forced it again: twice per read).

Without the bindings nothing changes: the encoder's terms are as they
were.

## The numbers

Instructions of the search, one core, 2,000 states, before → after:

| cell | before | after | ratio |
|---|---:|---:|---:|
| the family, its heaviest cell | 4,635 G | 54 G | 0.012 |
| the family, its second | 1,225 G | 34 G | 0.027 |
| a property's chain through a primed argument | 302 G | 9 G | 0.030 |
| the family, the base model | 1,630 G | 69 G | 0.043 |
| the family, its fourth | 685 G | 46 G | 0.067 |
| a second model | 8.3 G | 0.9 G | 0.105 |
| the family, its fifth – the record-heavy cell | 433 G | 46 G | 0.106 |
| a third model | 118 G | 22 G | 0.187 |
| the family, its sixth | 83 G | 29 G | 0.349 |
| the family, its seventh | 90 G | 56 G | 0.624 |
| the family, a cell that timed out before | – (a 900 s timeout) | 134 G | – |
| the worst cell | 1.21 G | 1.48 G | 1.233 |

Over the **621 cells**: a median of 1.001, a quarter under 0.986 and a
tenth under 0.915, a quarter over 1.012 and a tenth over 1.028; 118 cells
more than 2 % fewer instructions, 10 less than half; 82 more than 2 % more,
none more than a quarter; the sum 11.6 T to 2.9 T. Every output is
byte-identical except the cell that timed out before.

The three heaviest cells of the family complete with TLC's distinct
states – 36,641, 58,056 and 50,021 – and `NoError`; the study before had
the first of them time out at 1,500 s on one thread. On one thread the
record-heavy cell's search is 122 s of CPU on the final tree (236 s of
wall under the load above); the study before put TLC at more than 1,500 s
of wall on it with one worker. At four threads, under the load
above: its two larger cells 92 s and 129 s of wall; the study before, on a quiet
machine at eight, had them at 83 s and 109 s against TLC's 34 s and 53 s.
A flat profile at four threads puts the value clone and drop at 12 % of
the cycles (35 % at one thread and 64 % at eight, the study before), the
memo tables' lookups at 10 %, and `go_inner` at 28 %.

## What was tried and left

- **Bind every compound argument.** The first draft: the invariants'
  steps up 16 % on the record-heavy cell from the bindings' entry, a dozen
  cells 10 to 20 % slower, and the chain through a primed argument at
  540 G (the double force, above). Narrowed to the rule that landed.
- **Bind only what the body reads twice or more.** Reads counted on the
  surface body: the chain through a primed argument went to 13 G, for a
  parameter the body reads once is read many times once the body's own
  calls are inlined (`Given(L, …)` reads `L` once, and hands it to
  `Matching(L, …)`, which reads it per element). Replaced by "the body
  reads it".
- **A memo inside a `LET` keyed by what the definition reads**, as a
  recursive call is keyed by its definition's reads (`memo::facts`): the
  worst cell 1.47 G to 1.33 G and the tail lighter, but the record-heavy
  cell 46 G to 49 G, and four cells' reported "evaluations on fresh
  states, kept" moved – the invariant planner shares `facts`. Dropped:
  the mechanism of that last move was not understood, and a reported
  counter is not to move unexplained. It is the follow-up.
- **The reduction's analyser and the argument bindings.** The analyser
  walks a `LET`'s definition unconditionally, so a bound argument adds its
  variables to the footprint; with unused arguments not bound, the
  corpus's `--reduce` fingerprints are as before, and a bound argument the
  body reads adds only what the body reads. Not measured with `--reduce`
  on the corpus.

## Correctness

Every change: the three crates' 1,041 tests (1,036 and five), their doc
tests, rustdoc with warnings denied, clippy with the workspace's flags,
`cargo fmt`, the fourteen `just` gates. Each rule has a test TLC 2.19 pins,
shown to fail without it: the lowered shape of a bound argument and of an
`EXCEPT` reading `@`, with and without the bindings; TLC's value of `@`
through the bound accumulators (`[[a |-> 1] EXCEPT !.a = 5, !.a = @ +
100].a = 105`, and a chain of three); a cell of 9 states, 20 generated,
depth 3, where a `LET` in a value position reads the successor across the
branch that assigns it and a chain of `@` runs through a bound argument
whose third clause reads what the first left; and a cell of 27 states, 70
generated, depth 7, where a step is passed as an operator's argument
under a `LET` and a quantifier. Mutations: a kept value outliving its
binding, `@` reading the base, a step bound instead of walked – each fails
exactly one. The corpus: 621 cells, 620 outputs identical, the one that
differs timed out before.

## What is left

- **The mutants** (1,799 cells) were not run to the end on the final tree:
  the pass was started and stopped to land. A mutant that stops failing is
  the sharpest check the corpus offers, and it is owed.
- **A memo inside a `LET`** is keyed by the `LET`'s name, in the
  environment only once forced, and the lookup is bypassed on the first
  read in each scope: the bindings put more memos in that position, and
  the worst cell pays 23 % for it. Keying by what the definition reads is
  the fix sketched above, to be done with the invariant planner's
  counter understood.
- **Against TLC**: measured on the next snapshot under load (44 to 91),
  in the study after (`2026-12-21-explicit-scaling.md`): the family's
  eight cells at eight threads are at parity in sum, the three largest
  under TLC, the record-heavy cell at 1.2 times TLC's wall where it was
  6.2 – and at one thread, half of TLC's CPU on the three cells measured.
- **Eight threads cost 2.4 to 2.6 times one thread's CPU**: the study
  after found the larger part – a state reached by several threads of a
  layer was made a candidate once per thread, its invariants read each
  time – and fixed it; what is left there is the lowering once per pool
  thread and the cache.
- Everything the study before left: the fairness guarded by a state
  predicate, the composition's cells, the memo tables' memory.

## What this study does not show

Wall-clock on a quiet machine; the corpus's mutants on the final tree;
`--reduce` on the corpus; the cells the 2,000-state cap does not reach in
full.
