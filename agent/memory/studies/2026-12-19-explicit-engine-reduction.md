# The explicit-state engine and the solver: what the solver can do for a breadth-first search, and what it cannot

> **Study** – 2026-12-19. Inputs: `nixie-tla` at `75fd4632` for the
> baseline (the merge of #227) and the branch `perf/tla-explicit-reduction`
> for everything else; the public `tlaplus-examples` corpus; TLC 1.7.4 from
> the nix store. The machine was shared with other work throughout (a load
> average of 14 to 19 on 20 cores), so every wall-clock number here is
> indicative; the state counts, the generated counts and the counters are
> exact.

## The question

`nixie-tla check --engine=explicit` (#227) walks the state space the way TLC
does. It was put that the solver in the same binary could make that search
cheaper: static partial order reduction from SMT-proven commutativity,
SMT-proven elimination of invariant checks, AllSAT for tightly constrained
existentials, a bounded warm-up and an inductive fast path. Tracking issue
#234; designs #228–#233.

## What the engine spends its time on

`bcastFolklore` N = 4: 501,552 states, 9.7 M generated, 98 s against TLC's
34 s. A flat `perf` profile of the run (the call-graph is not permitted on
this host):

| share | in |
|---:|---|
| ~38 % | the allocator, `memcmp`, `memmove` |
| ~20 % | `Value` clone, drop, compare |
| ~13 % | hashing string-keyed environments |
| ~10 % | the evaluator |
| 3.4 % | admission: interning and the invariants |

The cost is per generated state; a search that generates fewer states saves
in proportion, and an invariant skipped saves little. The raw evaluator
speed is the larger lever and is not this study's.

## The solver on the candidate queries

Hand-written SMT-LIB on `nixie`:

| query | shape | answer |
|---|---|---|
| two deterministic local actions, four copies of the state | quantifier-free | `unsat`, 8 ms |
| `x' = 2x` against `x' = x + 1` | quantifier-free | `sat`, 7 ms |
| `[pc EXCEPT ![i] = 1]` against `[pc EXCEPT ![j] = 1]`, `i ≠ j`; `∪ {i}` against `∪ {j}` | quantifier-free, arrays, finite sets | `unsat` |
| the full diamond of two actions with `\E m \in 1..3` choices | quantified | `unsat`, 21 ms |
| "the same choice is still available after the other step" | quantified, sets | `unknown` |

Deterministic actions are a cheap decided query; non-deterministic ones are
decided sometimes; `unknown` is a real outcome and has to mean "dependent".
Nothing was built on these queries: see the verdicts.

## Reduction: what soundness turned out to require

**The action table (#228).** `Next` is split into leaf actions under every
binder around the action, each instantiated once per member of its bound
set; a binder over a set-valued state variable over the variable's frame,
with the membership kept as a guard. Each instance's footprint is read off
the shapes the enumeration assigns: `x' = [x EXCEPT ![i] = v]` writes the
cell `(x, i)`, `x' = x ∪ S` writes the cells of `S`, an application and a
membership read one cell, and anything unrecognised is the whole variable.
At cell granularity the process actions of a TLA+ specification are
independent across processes; at variable granularity none ever are, since
every action writes `pc`.

**Three things the first design got wrong, each caught by a test or by a
measurement, and each now pinned.**

1. *The breadth-first cycle rule.* C1 and C2 alone lose violations: with
   `A →α B →α A` and `β : A → C`, ample sets `{α}` never take `β`. A rule
   "reduce only when every ample successor is new or from this round" is
   sound but gave SpanningTree 210 reduced states where 3,510 had an
   independent ample set. What replaced it: run on independence alone, read
   the finished graph, force whole the sources of the back edges of a
   depth-first forest of it, and replay until every cycle holds a state
   expanded whole. SpanningTree went 3,184 → 2,020 states; Two-Phase Commit
   1,025 → 210 on its deadlock check.

2. *Visibility.* The first version reduced Two-Phase Commit from 8,832 to
   1,025 states **with its type invariant checked, and that was wrong**. A
   postponed action commuted past the ones taken reaches their *image* of
   its own successor, not the successor. `x: 0 → 1` as an ample set at
   `(0, 0)` while `z: 0 → 2` is postponed hides `¬(x = 0 ∧ z = 2)`: the
   reduced graph holds `(1, 2)` and never `(0, 2)`. An action may sit in a
   proper ample set only when it writes no variable a checked predicate
   reads. In TLA+ an invariant usually reads what every action writes – a
   type invariant reads everything – so **with a type invariant checked,
   the reduction is off**, on every corpus cell tried (ChangRoberts,
   SpanningTree, Two-Phase Commit). The pin is
   `a_violation_that_commuting_would_hide_is_found`; the run says why it did
   not reduce. The audit could not have caught this: it checks independence,
   and the independence was right.

3. *A frame that is not a fixpoint.* The split's frame crossing is
   guarded by a check on every state, and that check refused a run: the
   frame analysis returns a universe still growing at its round cap as if
   it were a fixpoint. On the bounded checker that read as an unbounded
   `NoError` for a violated invariant. #236, with its fix and two
   regression tests.

**Where the reduction applies, measured** (deadlock-only cells; the
explicit engine, one thread; `--reduce` against the unreduced search):

| cell | states, whole | time | states, reduced | time | replays | states ÷ |
|---|---:|---:|---:|---:|---:|---:|
| Two-Phase Commit, 4 RMs | 1,568 | 0.05 s | 78 | 0.01 s | 5 | 20× |
| Two-Phase Commit, 5 RMs | 8,832 | 0.39 s | 210 | 0.03 s | 6 | 42× |
| Two-Phase Commit, 6 RMs | 50,816 | 5.69 s | 582 | 0.33 s | 7 | 87× |
| Two-Phase Commit, 7 RMs | 296,448 | 37.89 s | 1,650 | 0.79 s | 8 | 180× |
| German's protocol, 2 nodes | 1,461 | 0.06 s | 583 | 0.20 s | 13 | 2.5× |
| allocator | 400 | 0.02 s | 400 | 0.11 s | 8 | 1× |
| bcastFolklore, N = 3 | 3,700 | 0.29 s | 3,700 | 2.26 s | 4 | 1× |
| CRDT, 3 nodes | 25,000 | 1.68 s | 25,000 | 5.00 s | 2 | 1× |
| SyncTerminationDetection, N = 9 | 513 | 0.04 s | 513 | 0.13 s | 2 | 1× |

The ratio grows with the processes, as partial order reduction should. Where
nothing commutes the machinery costs 3 to 8 times the time (the probes, the
tables and the replays), which is why the reduction is opt-in. The audit
(`--reduce=audit`) passed on every cell where the reduction fires, with the
same state counts: Two-Phase Commit at 4, 5, 6 and 7 RMs and German's
protocol.

**The memo of the state invariants (#231), measured by its counters** (on
by default; exact):

| cell | states | invariants | evaluations | kept |
|---|---:|---:|---:|---:|
| FlashWithMutex | 8,096 | 9 | 10,293 | 62,571 |
| ChangRoberts N = 6 | 40,261 | 2 | 40,689 | 39,833 |
| ChangRoberts N = 5 | 5,455 | 2 | 5,608 | 5,302 |
| German's protocol | 1,461 | 2 | 1,467 | 1,455 |
| CRDT, SpanningTree, bcastFolklore, SyncTerminationDetection | | a type invariant | all | 0 |

Where a second invariant reads fewer variables than the type invariant,
about half the evaluations are kept from an earlier state. A type invariant
alone reads everything and keeps nothing. Wall-clock moved by a fifth to a
third on the first four cells, on a loaded machine.

## Verdicts

| issue | verdict |
|---|---|
| #228 the action table | built; 21 unit tests; the audit checks on every state that the actions' successors are `Next`'s |
| #229 ample-set reduction | built, opt-in, sound under three conditions (ample ⊆ enabled and independent; invisible; every cycle holds a whole state). It applies to deadlock checks and to invariants that do not read what the actions write; a type invariant turns it off. The issue's "state invariants are preserved" was wrong and is corrected on the issue. |
| #230 SMT-certified commutativity | not built. Visibility, not independence, is what stops the reduction on the corpus: on every cell with a type invariant the pairs are dependent *and* visible, and a rescued commutativity would leave the action visible. The queries stay cheap where deterministic; the design stands for a day when an invariant leaves room and the footprints do not. |
| #231 the memo, SMT preservation | the memo is built. SMT preservation is not: its ceiling is the invariants' share of the run (3.4 % of the profile), the explicit lowering is not the bounded checker's (62 of 269 cells at most), and where every action preserves the invariant the bounded checker already proves it by k-induction. |
| #232 hybrid modes | assessed, not built: the inductive fast path is the bounded checker's k-induction, and the limit case of SMT preservation; a bounded warm-up wins only on wide, shallow models, which the corpus does not hold. |
| #233 the existential shortcut | not built; 16 of the 199 public specifications with a `.cfg` use `\E x \in a..b`, nearly all over a process index set. |
| #236 | a soundness fix with its two regression tests; on this branch. |

## What this study does not show

- The private 64-model corpus of #227 was not available to this study; the
  cells are public ones.
- Wall-clock on a shared machine. The counters and the state counts are
  what to quote.
- The reduction was not tried under liveness or fairness: the graph search
  needs every edge, and the run says so.
