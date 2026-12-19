# After the reduction: three candidates, two refinements and one proof

> **Study** – 2026-12-19. Inputs: `nixie-tla` at `870a44a7` (the merge of
> #237) for the baseline and the branch `perf/tla-explicit-next` for
> everything else; the public `tlaplus-examples` corpus; the `perf` profile
> of `nixie-tla`. The machine was shared throughout (20 cores, a load
> average above 14), so every wall-clock number is indicative; the state
> counts, the generated counts and the counters are exact. Issues #239–#244;
> the study before this one is `2026-12-19-explicit-engine-reduction.md`.

## The question

#237 landed the action table, the ample-set reduction and the invariant
memo, and left the reduction off on every public cell: each checks a type
invariant, which reads what every action writes. What is the next lever on
the explicit search? Three candidates were weighed, two refinements of the
reduction were forced by a measurement, and the SMT-assisted step the first
study set aside was built and measured.

## Who owns what

The branch `feat/tla-explicit-fast` (in flight, not this study's) owns the
constant factors of the hot loop: the allocator, interning, hashing, value
sharing, a memo of loop-invariant subterms. Its commits make `Value`
`Rc`-based. Everything here is algorithmic and composes with it; nothing
here touches a `Value`.

## Three candidates

**Threads.** The breadth-first loop is 99 % of a run and the work is a
frontier of independent states, on a machine with 20 cores. Blocked, for
now: once `Value` holds `Rc`s nothing holding a value can cross a thread.
The design is written down (#242) – a visited table sharded by the state's
hash, merged between layers, counters that stay deterministic because a
layer's states are intrinsic to the space – to be built after the fast
branch lands.

**Sleep sets.** They would cut *edges* while visiting every state, which
ample sets cannot do under an invariant that reads everything. Not planned
(#243): they are a stateless technique. In a stateful search a persistent
set loses states outright (`c(s0)` is never generated unless a path
returns to `s0`), the complete variant – every action awake at a state's
discovery – skips only the actions ordered before the discovery edge, under
2× on `bcastFolklore`, and the sound strong form is a wake-up discipline
(MPOR) that is a large build for a payoff the two refinements below already
take where there is one.

**Symmetry.** The largest possible win and the narrowest scope (#244).
Lamport's mutex breaks its symmetry on purpose (`beats(p, q)`: "if there is
a tie, the numerical process ID decides"), a ring has only its cyclic
automorphisms; full permutation symmetry is for anonymous processes
(`bcastFolklore`, Two-Phase Commit's cohorts, German's clients). It has to
be declared and checked as Murφ's scalarsets are, with shapes for `Node =
1..N` since a counter equal to 2 is not process 2. Explored, not built.

## Why `bcastFolklore` did not reduce: three findings

With its type invariant out of the way (the `-dl` cells), `--reduce` gave
3,700 states for 3,700 on N = 3. Three separate causes, each found by the
one before it.

1. **The footprints were too coarse** (#239). `rcvd'[self] # {}` was read
   as a read and a write of the whole of `rcvd` – it lowers as the
   application of `rcvd'`, a shape the walk never matched – and `msgs
   \subseteq sent` read all of `sent` against every sender's union. After:
   a successor cell is a cell; a subset choice in direct positive position
   is a *monotone read*, which no addition disturbs and every removal or
   whole write does. 4,608 of 4,800 cross-process pairs independent, the
   192 left being crash against crash on `nCrashed`.
2. **A self-loop is a cycle** (#240). The ample sets qualified from every
   state and the replay undid every one: `Receive(p)` with `msgs =
   rcvd[p]` is a `Next` step whose successor is the state, every state has
   one, and C3' forbids a cycle without a state expanded whole. The theorem
   does not need this: an ample set without its self-loops is still inside
   the enabled actions, independent and invisible. Such an action now
   leaves the ample set when the actions that stay are independent of it.
3. **Every interleaving reaches every state.** The re-receive writes the
   moving step's cell, so it stays dependent and the state goes whole; and
   underneath that, every dependence in `bcastFolklore` is *enabling* –
   nothing is disabled but a crashed process's own steps – so the ample
   orderings reach all 3,700 states. Ample sets shrink a space only where
   contention or disabling leaves states that one interleaving alone
   reaches. The run now says that nothing was reduced, instead of reporting
   a reduction of zero states.

What finding 2 is worth where states are reducible, deadlock-only cells
(states; #237 → now):

| cell | #237 | now | generated, now |
|---|---:|---:|---:|
| Two-Phase Commit, 4 RMs | 78 | 64 | 143 |
| 5 RMs | 210 | 144 | 335 |
| 6 RMs | 582 | 320 | 767 (from 3,139) |
| 7 RMs | 1,650 | 704 | 1,727 (from 10,653) |
| German's protocol | 583 | 583 | 919 |

The audit passes on every cell, the reduced and the audited run exploring
the same states.

A cost the table shows: a binder over a data choice (`\E msgs \in SUBSET
(Proc \X M)`) is instantiated like a process, 16 instances per process at
N = 4, 320 actions probed for enabledness at every state. Crossing a binder
only where its value reaches a written cell is the follow-up.

## The solver's 1-induction, and what it costs

The limit case of #231's SMT preservation, built as `--induct` (#241):
each state invariant is asked alone and then all together – whether one
step out of any state satisfying it ends in one that does not – through the
bounded checker's own code. An `Unsat` and the invariant holds of every
reachable state, so it leaves the search, and what it read stops keeping
actions visible to the reduction.

Asked before the search, it was a mixed bet. On the public cells (the
`perf` profile, a shared machine):

| cell | search alone | asked first | the solver |
|---|---|---|---|
| `bcastFolklore` N = 4 | 78.5 s | 77.8 s | `TypeOK` proved in 4 s; a tenth of the run |
| german2 | 0.08 s, 1,461 st | 0.65 s; with `--reduce`, 1,293 st | `TypeOK` proved, `Coherence` refuted |
| SpanningTree, TCommit | 0.02–0.3 s | 0.04–1.7 s | proved |
| ChangRoberts N = 6 | **1.0 s** | **18 s** | undecided: the base query alone runs out |
| Lamport's mutex N = 3 | 51 s | 60 s | `TypeOK` not encodable; `BoundedNetwork` undecided |

### What a proof costs, and what a failure does

Every query was instrumented with the conflicts the solver had counted when
it answered, and the cells run under budgets from one conflict to none:

- **Every proof is cheap in conflicts.** The step query of all fourteen
  proofs took at most **2,592** (`SpanningTree`, 6 nodes); `bcastFolklore`
  N = 4 took 2,247, most took under 300.
- **A failure is not expensive in conflicts; it is expensive in time per
  conflict.** `kvsmall` spends eight seconds on 300 conflicts, `flash2`
  needs thirteen for its base query. A conflict budget alone cannot make a
  failure cheap; only a clock can, and a clock is nondeterministic.
- **The base query was the dearer of the two** where it failed: it alone
  ran out on ChangRoberts and on `flash2`. And it is unnecessary: "every
  initial state satisfies the invariant" is a handful of evaluations for
  the search, which enumerates the initial states anyway.

### The gate

Three cheap gates follow from that, and `--induct` is now built on them:

1. **The base case by evaluation.** The initial states are enumerated and
   evaluated, as the search will; an invariant that fails in one is not
   asked. The solver is asked the step alone.
2. **Conflicts before the clock.** A budget of 4,000 conflicts keeps every
   proof seen; five seconds bound the queries whose every conflict is slow.
3. **The search is the gate.** The solver is asked once the search has
   found 50,000 states and still goes on, never before: a search that ends
   earlier – a verdict, a budget, the last state – pays nothing. The
   search's state stays alive while the question is asked (the evaluator's
   scopes are save-and-restore guards), and it goes on from where it was,
   no longer checking what was proved; if a reduction could not apply
   before and can now, the search is replayed from the first state.

Measured after the gate, first on the tree before the fast branch and
then on top of it (`2eb81dba`: interned names, shared values, a memo of
loop-invariant subterms):

| cell | before the fast branch | on top of it |
|---|---|---|
| ChangRoberts 6 (40,261 states) | 1 s; never asks | 0.3 s; never asks |
| Lamport's mutex 3 (724,274) | 51 s; asks at 50,000, 1.7 s, nothing proved | 20.4 s plain, **24.0 s** with the gate |
| `bcastFolklore` 4 (501,552) | 78 s plain, 77.8 s; `TypeOK` proved in 3 s | 23.9 s plain, **25.5 s** with the gate |

The fast branch made the search three times faster and the solver none, and
the balance turned: what the induction saves is an invariant's evaluations,
and on top of the fast branch they cost less than the proof. On the public
corpus `--induct` is now a bounded cost and no measurable gain – two to
four seconds on searches of twenty to twenty-five – and it is left opt-in;
`--reduce` does not ask. What would justify it is a long search that the
proof lets a reduction shrink: none of the public cells is one, and the
private corpus was not measured.

## A cost found on the way: the frame analysis formatted its candidates

Profiling the preparation of `smr` (MultiPaxos), which the solver takes a
hundred seconds to decline, showed two thirds of it in `Debug`-formatting
kernel terms into strings: the frame analysis deduplicated its candidate
elements by their `{:?}` rendering, re-formatting every universe on every
round of its fixpoint. Deduplicating by the term itself (`Kera` now derives
`Eq` and `Hash`) and hashing with the workspace's hasher, measured with the
bounded check at depth 0, two runs each, back to back:

| cell | before | after |
|---|---:|---:|
| `smr`, declined for a type error after its preparation – before the fast branch | 75–79 s | **23 s** |
| the same, on top of the fast branch | 92–110 s | **26–39 s** |
| `alloc`, before the fast branch | 1.1–2.6 s | **0.2–0.3 s** |
| `alloc`, on top of it; ChangRoberts 6, `kvsmall`, `crdt3` (the solver's time) | unchanged | unchanged |

What remains of `smr`'s 26 s is the coarse frame pass that runs over every
state variable *before* type inference, in rounds capped at `4 · variables
+ 16`; a specification inference will decline pays all of them. A worklist
that re-walks only the assignments a changed universe can affect is the
follow-up.

## Verdicts

- Nothing changes by default. `--induct` asks the solver once a search has
  50,000 states and still goes on, the question is bounded, and the run
  says what it asked and what it proved; a search that ends before pays
  nothing. On top of the fast branch it costs two to four seconds on the
  two public cells long enough to ask, and gains none: opt-in.
- The reduction's footprints are finer and its ample sets no longer
  collapsed by a process that can re-read what it has read: Two-Phase
  Commit's deadlock cells halve again.
- The SMT-assisted step is real but narrow on this corpus: every proof is
  cheap, most searches are cheaper than the proof would be, and the gate
  keeps the two apart. Its lasting value is the chain it closes – a type
  invariant proved leaves, and the reduction applies to what is left.
- The frame analysis' preparation is three times faster where it
  dominated (`smr`); the bounded checker gains what the induction beside an
  explicit search gained.
- The two large levers left are not SMT's: threads (#242, after the fast
  branch) and symmetry for anonymous processes (#244).

## What this study does not show

The private corpus of #227 (269 cells): none of this was measured on it.
The wall-clock on a quiet machine. Whether `--reduce` pays for itself in
time on any cell where more than a few hundred states are reduced: its
probing cost is per action per state, and the unreduced search's one
enumeration is cheaper than 320 probes. The tail #230 is left open for.
