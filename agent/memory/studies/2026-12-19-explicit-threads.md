# The explicit search on several threads, the liveness search behind it, and three defects of the front end

> **Study** – 2026-12-19. Inputs: `nixie-tla` at `2eb81dba` (the branch of
> #238, one thread) for the baseline and the branch
> `perf/tla-explicit-threads` for everything else; the private corpus of
> #227 as it stood at one commit of its tree (502 configurations over 96
> models, and their 1,508 mutants: the tree moves daily, so one snapshot was
> taken and every tool ran on it); TLC 2.19 from the nix store. The machine
> was shared with other work throughout – a load average of 40 to 60 on 20
> cores, 8 of them P-cores and 12 E-cores – so every wall-clock number here
> is indicative; the CPU seconds, the state counts and the counters are
> exact. Unless said, TLC ran with 8 workers on the P-cores and nixie with
> 8 threads on the E-cores.

## The question

#238 made the hot loop of the explicit-state engine fast: on one core it is
level with TLC on the corpus's heavy cells. #242 designed the threads and
said what blocked them: a `Value` on `Rc`s. What does the corpus gain from
N threads, and what is left once the search is parallel?

The answer to the second question was not what was expected. Once every
cell of the corpus was run beside TLC, the time was not where the search
is: three defects of the front end came out, each of which had nixie
checking something other than the model on a part of the corpus – on the
mutants, the unmutated model. They are below, after the threads.

## What was built

**A value crosses a thread.** `Value`'s containers are `Arc`s and a `Name`
is `Arc<str>`, interned in the process rather than in a thread: equality is
by address, so two threads must agree on the one allocation of a text.
The interner is sharded by the text's hash (64 mutexes behind a
`LazyLock`). What one thread pays for it is 1.9 % more instructions on a
cell of 109,044 generated states (39.97 G to 40.72 G, `perf stat`, one
pinned core) – the atomics of the reference counts.

**The layer-synchronous search (`nixie-tla-check/src/explicit/search.rs`).**
A layer's frontier is given to N threads, the calling thread among them; a
layer of fewer than 32 states is the calling thread's own. Each thread
lowers the specification for itself (its terms carry memo tables), keeps
its own enumerator and evaluators, and reads the search's tables without a
lock; a successor whose row the index holds is known at once, and any other
is a candidate, its values in the thread's own table until the merge. The
merge takes every candidate in order of *(frontier position, successor
position)* and gives each its index, its parent and its place in the next
frontier as the one-threaded search would have. So the states found, the
depth, the generated count, the edges, the trace a violation prints and the
invariants' evaluations are the one-threaded search's on every N. A thread
that finds a violation or an error publishes its state's position: the
states before it are still expanded in full, the ones after it are left,
and the least event is reported. `Spec` keeps what it was lowered from (a
lifetime parameter) so a thread can lower it again; the budget is read at
the merge, where the states have their indices. The reduction runs on one
thread, as before.

**The fairness facts in the search.** Once the search is parallel, what
the graph decides took over: on a cell of 29,510 states and 643,989
generated, the pass of one thread over the finished graph that read the
fairness facts was 4.3 s of a 7.6 s run. The threads now read them as they
expand the states – assumed and enabled per state, taken per edge – and
the merge places them by edge id. Nothing is read on a stuttering step: a
clause's step is `<A>_v`, `A` with `v` changed, and a step that changes
nothing is never one. The pass remains for the reduced search, and
`NIXIE_TLA_DEBUG_FACTS=1` runs it beside the threads' facts and refuses
where they differ.

## What the corpus found first: three defects of the front end

**A configuration's replacement of a definition did not reach the model's
own uses of it.** `name <- with` rebounded the root's name space. A
definition the root *extends* is lowered in its own module's scope, where
its names are read in that module's table first: the model's `Next` went
on calling the rule the configuration had replaced. That is the form of
mutation testing – `<Model>Checks.tla` extends the model, writes a rule
wrongly, and a `.mutant.cfg` puts it in place with `Rule <- Mut_Rule` –
and on the corpus's 1,508 mutants nixie explored the unmutated model's
states and reported `NoError`: 335 of the first 408 it ran, where TLC
reports the invariant each mutant breaks. A declared `CONSTANT` replaced
by a definition did reach the extended module (a test said so); a
definition replaced by a definition did not. The rebinding now lands in
the table of the module that defines the name as the root resolves it.
Test: a model and its checks, TLC's verdicts pinned.

**A recursive operator, read through a module that extends its own, was
inlined.** In that module's own scope a use of a `RECURSIVE` operator was
expanded as any definition is – into itself, until "inlining exceeded the
depth limit of 64". Every `<Model>Checks.tla` of a model with a recursive
operator was declined: the mutants of three models, 58 of the same 408.
The context a module is read in its own scope is now marked, and under it
the operator is called as at the root, its body lowered once under the
context of the module that defines it. Under a `WITH` substitution it is
inlined as before. Test: TLC's verdicts on a model with a recursive rule,
from its file, from an extending module, and with the rule mutated.

**Fairness behind a constant, written as a disjunction, was refused.**
`Fair => WF_v(A)` was read; `~On("custody") \/ (WF … /\ SF …)`, the way
the corpus's one composition states it by the parts a configuration
switches on, was "a temporal clause other than fairness". The two are the
same formula (`c \/ F` is `~c => F`); the clause is now reported as
fairness with a condition, decided per instance from the constants. Nine
configurations were declined for it. They are declined still, for a
fourth reason (below).

**The lowering budget** was a hundred thousand steps; a model whose `Next`
is a product of 27 actions over a set of tasks lowered past it. Seven
configurations were declined. The budget is a million.

Each has a test TLC decided first, and each test fails without its fix.

## What the corpus found next: the liveness search

On the cells with liveness properties the graph's search was 99 % of the
run, on one thread and on eight. A cell of 81,816 states spent 6.8 s in
the search and 776 s deciding two properties (a build of this branch before
the fix below; the #238 binary ran the same code there); a cell of
1,095,584 states did not finish in 900 s, and a profile of it put 80 % in
those passes. The search's own counter said why: 996,484 and 3,366,976 SCC
passes for the two properties of the first cell.

The cause was a quadratic, and under it a cost proportional to the graph
where the work was a handful of states. `fair_components` prunes a
component to strong fairness and re-splits what remains, once per removed
set of states; each re-split walked the whole graph to skip its states,
zeroed three arrays of the graph's size, built an adjacency list with one
allocation per state, and marked membership with a scan of the component
per state (`comp.contains`) – on a component that was most of the graph.

Each was made proportional to the work:

- membership by a mark, not `comp.contains` (`prove::fair_components`);
- the adjacency as an offset array and a target array (`prove::components`);
- a re-split over the component's own states (`prove::components_of`),
  with membership and local index by a stamp (`prove::Scratch`), never
  cleared per component;
- an edge's "inside" by the stamp, where a mark per state of the graph was
  allocated per component (`prove::inside_edges`);
- a temporal assignment no initial position can reach is skipped: a lasso
  is entered at one of them, and no other carries one (`prove::entered`);
- the length of a component's entry chain memoised (`prove::prefix_len_of`).

None changes what is computed; the tests of the liveness search (the
temporal-property, fairness and ranking suites) pass unchanged, and the
verdicts on the corpus are the baseline's.

| cell | states | #238, one thread | after, one thread | search | liveness |
|---|---:|---:|---:|---:|---:|
| two liveness properties | 81,816 | past 1,800 s (a timeout) | 28 s | 6.4 s | 22 s |
| one liveness property, 2 strong clauses | 1,095,584 | past 900 s | 177 s | 140 s | 32 s |

The SCC passes are as many as before: the fixpoint removes about one
state per round, and that is its shape. A round is now microseconds; the
remaining cost is the allocation each round makes, which reused buffers
would take out.

**The passes on the threads: measured, and not kept.** Each temporal
assignment of a property's tableau is pruned and examined alone, so the
assignments were given to the threads (the graph and the product are
plain data now). On a cell of 59,883 states whose property has ten
temporal atoms – 1,024 assignments, 508 of them reachable – the
property's search went from 59 s on one thread to 49 s on eight: nothing.
The passes are not where the time is at that many atoms. The product is:
its step rows are built for every edge and every assignment, and the
reachability over every position, before any pass starts – and there
TLC finishes the whole cell in 24 s where nixie takes 91 to 153. That
product is the next thing to understand, and it was not this session's.

## Correctness

Eight tests in `nixie-tla-check/tests/threads.rs` hold every thread count
(1, 2, 3, 4, 5, 8) to the one-threaded report, the trace printed included,
on cells TLC decided first: a deadlock found whole, a violated invariant, a
violated step property, a liveness property under fairness (proved and
violated), the budget, the reduction on one thread, and a small layer left
to the calling thread. Two more pin what a value crossing a thread rests
on: a compile-time `Send + Sync` on `Value` (`nixie-tla/src/value.rs`) and
a name interned on two threads being one allocation
(`nixie_tla::kera::name_tests`). Each fix was checked by mutation:

| the fix | without it |
|---|---|
| the pool is told to quit only when the scope ends | the first shared layer waits forever: the tests fail in `PATIENCE` (6 s under the mutation) |
| a layer is taken once per thread (by an epoch) | a fast thread takes a layer twice and the count is short: 12 of 12 runs fail |
| the fairness facts read in the search | an inverted "taken" on an edge is refused by the audit test |
| the invariants' evaluations counted as one thread counted them | the pinned count is low by the states times the invariants with no readable projection |
| one interner for the process | two `Name("shared")` compare unequal |
| `Arc` in a `Value` | the `Send + Sync` assertion does not compile |

On the corpus snapshot:

- **Eight threads against one**: identical output, the traces and the
  counters included, on the 158 cells both passes had finished when this
  was written; none different.
- **The facts audit**: 163 cells at eight threads with
  `NIXIE_TLA_DEBUG_FACTS=1`; no refusal.
- **Against TLC**, on those 163 cells: 79 agree on the verdict, the
  distinct states, the generated count and the depth; 16 differ in the
  depth alone, TLC's count the larger by one or two (below); 58 differ in
  the generated count alone; the 10 others are the composition's nine
  cells (below) and one timeout, the model of 27 actions at 2,400 s;
  **no cell differs in its distinct states**.
- **The mutants**: 312 of the first 314 run on one thread fail what their
  first line names, as they must and as TLC finds them; the two others
  exited 75 – a checks module's *recursive* rule put in place of a rule
  the model's `Next` calls, inlined until the depth limit. Fixed in the
  branch (`a_recursive_rule_of_the_checks…`), after the passes had
  started: they were run on the build without it.
- **The solver's gate** (#245, `--induct`), rebased onto: read before a
  layer as the loop read it before a state; the same counters on one, two,
  four and eight threads on a 51,076-state grid.
- **TLC's depth at eight workers is not the graph's.** On a cell of
  29,510 states TLC with 8 workers reports depth 12 and with 1 worker 11,
  which is nixie's on every thread count; on another it reports 20 against
  18. The depth of a complete breadth-first search is intrinsic to the
  graph, and nixie's is that.
- **The generated count is a convention.** On 86 cells of the first 198,
  nixie's generated count is 5–9 % under TLC's with the distinct states
  and the depth equal; the #238 binary reports nixie's number on the same
  cell, so this is the enumeration's, not the threads'.
- **What remains declined**: nine cells of the one composition that
  instances other models' modules. Its guarded fairness is read now; what
  is left is a property *through a named instance* whose body is a
  specification written as a property – `ThroughMutex!Steps` with `Steps
  == Init /\ [][UNCHANGED vars \/ Next]_vars` – which needs two things
  the front end has not: the temporal walk through an instance's
  substitution (a bare name is walked, a qualified one is lowered by the
  ordinary path, which refuses a subscripted action), and the semantics of
  `Init` in a property (the first state alone, where the engine's `[]P`
  conjuncts bind every state). TLC checks them. Seven cells of a model
  whose `Next` is a product of 27 actions over a set of tasks lower now
  and are slow: its small configuration checks in 7.4 s of search on eight
  E-cores for 1,259 states (260 µs per generated state against TLC's 28),
  and its largest does not finish in 900 s.
- **Out of memory.** Run eight threads on the biggest cells beside three
  other passes on a machine whose memory other work holds two-thirds of,
  and the kernel kills the process (`rc -9`): a 2.5M-state cell and a few
  beside it. Each is to be run alone; none is a verdict.

## At eight threads against TLC

The snapshot, the heaviest cells both tools finished with the same
distinct states (151 at the time of writing), by what they check and not
by name: TLC with 8 workers on the P-cores, nixie with 8 threads on the
E-cores, both under the load above. Wall and CPU in seconds; search and
liveness are nixie's own phase times.

| states | what it checks | TLC wall | nixie wall | nixie/TLC | TLC CPU | nixie CPU | search | liveness |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 2,520,891 | no liveness | 230 | 250 | 1.09 | 1324 | 825 | 250 | 0 |
| 1,095,584 | one liveness property, 2 strong clauses | 145 | 113 | 0.78 | 239 | 260 | 70 | 38 |
| 627,052 | liveness | 139 | 72 | 0.52 | 150 | 198 | 30 | 39 |
| 539,453 | liveness | 137 | 97 | 0.70 | 251 | 388 | 66 | 30 |
| 81,816 | two liveness properties, 1,024 assignments | 130 | 25 | 0.19 | 361 | 35 | 3 | 22 |
| 454,665 | liveness | 87 | 61 | 0.70 | 106 | 107 | 29 | 28 |
| 37,838 | a model of 27 actions | 82 | 951 | 11.64 | 223 | 5149 | 944 | 6 |
| 278,926 | liveness | 78 | 47 | 0.60 | 131 | 195 | 33 | 14 |
| 293,761 | liveness | 76 | 39 | 0.51 | 118 | 142 | 22 | 16 |
| 213,879 | liveness | 49 | 56 | 1.14 | 198 | 209 | 37 | 18 |
| 107,587 | liveness | 42 | 25 | 0.59 | 79 | 96 | 17 | 7 |
| 50,021 | a model of 27 actions | 41 | 51 | 1.25 | 163 | 274 | 50 | 0 |
| 1,010,848 | liveness | 35 | 47 | 1.34 | 76 | 140 | 32 | 15 |
| 50,985 | liveness | 34 | 38 | 1.12 | 65 | 94 | 26 | 12 |
| 143,217 | liveness | 33 | 38 | 1.15 | 72 | 92 | 26 | 12 |

151 cells both finished with the same states: TLC wall 2126 s, nixie wall 2702 s; TLC CPU 5468 s, nixie CPU 10398 s; nixie search 2178 s, liveness 477 s.

- On the 41 cells TLC takes 10 s or more, nixie at eight threads is at
  parity: the median of its wall against TLC's is **1.00** (faster on 20,
  slower on 21). On the same kind of cells one thread was a median of
  **5.16** (37 cells, the one-thread pass).
- On the 110 cells TLC takes under 10 s, the median is **0.18**: the JVM's
  start-up is most of TLC's time there.
- Eight threads against one, on the 49 heavy cells the one-thread pass had
  reached: a median of **0.21** of the one-thread wall.
- CPU seconds are nixie's weakness where it is slower: 1.5 to 2× TLC's on
  the cells with liveness (its graph search is one thread, and the
  product at many temporal atoms is built whole), and 23× on the one cell
  whose model has dozens of actions (below).

The eight-thread pass ran on the build before the rebase onto `main`
(#238 and #245 merged meanwhile); the rebase changes no default run.

## What is left

1. **A quiet machine.** Every wall-clock number above was taken under a
   load of 40 to 90; the speedup of the search alone, phase by phase, was
   2.4× to 3.7× on eight E-cores starved to a third of each. The heavy
   cells should be timed again, TLC and nixie interleaved on the same
   cores.
2. **The product at many temporal atoms**: a property with ten has 1,024
   assignments, and the product and its reachability are built for all of
   them before any pass starts (the 59,883-state cell above: TLC 24 s,
   nixie 91 to 153 s). TLC's liveness check has no such product to build;
   how it reads a conjunction of ten implications is the question.
3. **The corpus passes with the fixes** were still running when this was
   written: 163 of 502 cells at eight threads (in the slow cells of the
   model of 27 actions), 158 on one thread, 395 of the 1,508 mutants and
   plain cells on one thread. The rest is to finish them
   (`corpus_run.py --shard`).
4. **Buffers reused across the fixpoint's rounds** in the liveness search:
   each round allocates a dozen small vectors, and there are millions of
   rounds.
5. **The reduction on several threads**, and its audit over the corpus.
6. **The composition's nine cells** (TLC checks them): a property through
   a named instance whose body is a specification written as a property.
   It needs the temporal walk through an instance's substitution, and
   `Init` in a property binding the first state alone, where the engine's
   `[]P` conjuncts bind every state.
7. **The cost of a model with dozens of actions**: 2.5 ms per generated
   state against TLC's 0.1 on its largest configuration (950 s of search
   for 37,838 states where TLC ends the cell in 58 s), and its smallest
   0.26 ms against TLC's 0.03. A flat profile of the smallest, on one
   thread: 16 % in the evaluator's walk, 19 % cloning and dropping
   values, **14 % in `Name::new`** – the model builds strings as it runs,
   and every string value is interned at its every evaluation – and 9 %
   in the preparation, which a 1,259-state cell does not amortise. The
   interner is the process's now, behind a mutex; a string cached in its
   kernel node would not be looked up per evaluation at all.
8. **Memory at eight threads** on the biggest cells, alone: unmeasured
   (they were killed only beside three other passes).
9. **The `sys` time**: close to a third of a one-thread run's CPU time was
   in the kernel on the baseline (1.8 s of 6.3 s on one cell), page faults
   of the allocator's; unexamined.
10. **The inlining depth** is a thousand and twenty-four now, with the step
    budget behind it; hash-consing the kernel would close the budget
    properly and make both moot.
11. **Whether `--workers` should default to the machine's cores**, as
    TLC's `-workers auto` does. It defaults to one: a run is reproducible
    and `measurement.md` §2 is kept without argument.

## What this study does not show

The wall-clock on a quiet machine. Whether `--reduce` pays in time on any
corpus cell. Liveness under more than sixteen strong-fairness instances,
where the pruning alone decides.
