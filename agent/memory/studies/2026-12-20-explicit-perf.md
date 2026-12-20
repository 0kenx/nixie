# The explicit search against TLC on one core and on eight: names, facts, memos, guards, and an overlay for records

> **Study** – 2026-12-20, the session after [the threads](2026-12-19-explicit-threads.md):
> `perf/tla-explicit-threads` on `main` after #238, #245 and #265, ten
> commits more. Inputs: the private corpus of #227 at one commit of its
> tree (502 configurations, 560 with the mutants its directories carry;
> the tree moves daily), TLC 2.19 from the nix store. The machine was
> shared with other work for most of the session – a load average of 40
> to 98 on 20 cores, 8 P-cores and 12 E-cores – so instruction counts
> (`perf stat`, deterministic) decided every change, and CPU seconds said
> what the counts cannot, the cost of a contended atomic. The wall-clock
> table at the end was taken on the one quiet hour, tools alternating on
> the same cores.

## The question

#242's threads made the search run on eight cores; on the heavy cells eight
threads took 0.21 of one thread's wall. What kept them from TLC, and what
kept one thread from it? The answer was not where the time had gone
before. Measured by instructions of interpretation (`NIXIE_TLA_DEBUG_STEPS`,
a count of the evaluator's steps by kind of work, since removed), on a
cell of 89,568 states with sixteen fairness clauses:

| kind of work | steps | share |
|---|---:|---:|
| generating successors (`Next`) | 147 M | 18% |
| the fairness facts: "taken" on every edge, every instance | 437 M | 53% |
| the properties' step conjuncts on every edge | 147 M | 18% |
| enabledness probes | 62 M | 7% |
| invariants | 10 M | 1% |

And `NIXIE_TLA_TIMES` – now reporting CPU time, since wall-clock read 1.4 s
and 124 s for one phase of one cell in two runs of a morning – agreed: the
search's own phase, the fairness facts included, was three times the
state generation. On a cell of 476,690 states the properties' step
conjuncts were half of everything. So the liveness *search* on the graph
was cheap since the day before; what cost was reading the facts and the
properties on every edge.

## What landed

**The laps report CPU time, then the memory held.** `NIXIE_TLA_TIMES=1`:
each phase's CPU time, every thread's counted, from `/proc/self/stat`
without a dependency; the wall time after it; the resident size at the
lap. The runner and this study read the first number. The memory said
which phase holds it: on that cell of 89,568 states the *search* ends
holding 750 MB, and the graph's search adds 60 – the memo tables, a
node's 65,536 entries of some 500 bytes each when full. A smaller capacity
(4,096) cut it to 176 MB and cost nothing there – and a tenth of the
instructions elsewhere (a cell of 109,185 states), so
the capacity stayed.

**A name is an index into the process's table.** A `Name` was a counted
pointer to its text, and the search clones a name with every assignment,
every trail entry and every binder: each clone an atomic change of a
cache line every thread held. A third of the eight threads' cycles went
to counting names and values, and eight threads cost 86% more CPU than
one. A name is now an index with the hash of its text: a clone copies two
words, a lookup writes one. The table is kept in chunks set once
(`OnceLock`) and never moved, so reading a name's text takes no lock –
and the crate still denies `unsafe`, which ruled out the raw-pointer
publication first drafted. A string literal is interned when it is
lowered (`Kera::Str` holds the `Name`), not each time it is evaluated: on
the record-heavy model below that was a fifth of its cycles.

**The state-only subterms of a term read again and again are memoised
wherever they stand** (`memo::plan_state`), for the fairness steps and the
properties' step conjuncts. `plan` did so inside loops alone, and left
recursive calls alone, for a sound reason: a recursive body reads names
its arguments do not show. The reason has a precise fix – the call's node
carries those reads as its own free names, to a fixed point through the
operators it calls – so the key holds every name the value depends on.
On the cell above this cut the step readings by a quarter and the probes
by half: not enough, because the cost was the *number* of readings, not
their size.

**The fairness facts are read by enumeration.** A step is taken on an
edge exactly when the edge's target is a successor of the step from the
state, and enabledness is the step having a successor at all. So each
step's successors are enumerated once, as `ENABLED` enumerated the first,
each by its row, and every edge is compared to them: a comparison of rows
per edge, where there was a reading of the step per instance per edge.
The enumeration goes one successor further than the state has edges (an
action of the specification has no successor that is not an edge; one more
tells a complete enumeration from a cut one) and stops when every edge is
accounted for; past that an edge is read by evaluating the step, as every
edge was. A first draft stopped at two successors, on the guess that a
step with several cost more to enumerate than to read: wrong by 40 times –
a step choosing among branches cost 2,243 steps to read and a walk per
successor to enumerate. On the cell above the facts went from 356 M steps
to 148 M; on the cell of 476,690 states to nothing. The step of a clause
with a tuple subscript is read as `~(v' = v)`, one guard: the disjunction
of the components' changes is a branch to the enumerator, and the same
successor came out once per component changed. `NIXIE_TLA_DEBUG_FACTS`
– the audit that reads the facts by a pass over the graph and refuses
where they differ – held on every cell.

**The properties' step conjuncts are kept by the two states' values of
what they read** (`step_reads`, the per-layer table of the search). An
`[A]_v` conjunct of a temporal property is read on every step, and its
truth depends on the variables it reads alone; the states of a layer
share their values, and most steps settle as one before them. On the cell
of 476,690 states 290 M steps became 4 M. Nothing of it is reported:
which thread sees which step is not a thing a run says
(`measurement.md` §2).

**A property that is a conjunction is searched conjunct by conjunct.**
The graph search's product has `2^m` positions per state in `m` temporal
nodes and is capped at ten. A conjunction is violated where one of its
conjuncts is; the conjuncts are searched one at a time, `2^m1 + 2^m2` for
`2^(m1 + m2)`. With the lowering fixed next to it, the corpus's seventeen
cells refused for twelve and fourteen nodes are proved, one of 20,020
states in three seconds on eight threads.

**Three defects of the front end, each found by a cell TLC reads:**

- a set map whose element expression holds a membership, `{IF x \in S
  THEN a ELSE b : x \in T}`, was read as a filter by the scan that tells
  the two apart (a `\in` before the top-level `:`): the scan reads a `\in`
  as the filter's only where it follows a pattern (an identifier, or a
  tuple of them). Six cells, two seconds each in TLC, were not loadable.
- a bounded quantifier around a temporal formula was temporal at the top
  of a property but not under a conjunction, and the conjunction was
  lowered whole as a state formula and met `<>`. `is_temporal_kind` walks
  into quantifiers and `LET`s.
- a fairness step the enumeration cannot read is refused with its reason;
  a placeholder had taken its place.

**A quantifier's own guards are decided once.** The leading conjuncts of a
`\E`'s body that read none of the quantifiers it sits under are the
quantifier's guards, decided once rather than once per member. On the
search's instructions: a cell of 539,453 states 1,523 G to 454 G (70%);
one of 50,985 states 155 G to 71 G; one of 109,185 states 35%; a cell of
476,690 states 16%; three cells of a flat `Next` 1 to 2%. An empty domain
decides nothing – the first draft decided over one, and read a division by
zero no member would have reached. Nothing is hoisted in `Init`, nor over
a `LET`, a recursive call or a prime, nor while steps are being named for
`--dump` (the rebuilt body is a new node, and the role read at the term as
lowered would be lost with it).

**An `EXCEPT` on a shared record is an overlay, not a copy.** The last
stand of the record-heavy model: a model of 36,641 states whose every step
rebuilt a kernel record through thousands of `EXCEPT`s, sixteen times
TLC's wall at eight threads and *slower than on one thread*. Eight
separate one-thread processes ran at full speed side by side (37 s alone,
40 to 58 s each), so the machine was not the limit; the count of
references was. An `EXCEPT` on a record another holder keeps copied it, a
reference count per field, each an atomic change to a cache line every
thread holds – the fields of a state's record being what all of its
successors share. The profile: 35% of one thread's cycles in `Value`'s
clone and drop, 64% of eight threads'. A record is now kept flat or as an
overlay of its base, flattened when its changes grow to the base or two
overlays deep, and read as its fields whatever its shape. On that cell,
optimised builds: one thread's CPU 1,347 s to 907 s; eight threads' CPU
4,834 s to 2,163 s and wall 732 s to 346 s.

## What was tried and left

- **Scoped memos in `Next`, with equal subterms consolidated modulo the
  names of bound variables** (300 lines: a content hash over free names
  by text and bound names by their binder's content, an exact
  alpha-equivalence on a match). The idea: inlining lowers a helper once
  per use, so a menu of calls that 28 actions share is 28 trees, and one
  memo could serve them all. Measured by instructions: *more* on all
  eleven cells tried (1% to 31%), and 3% fewer on the model it was built
  for. A lookup costs a key per input, a hash and an insert that clones
  its inputs; the helper was not the cost. Dropped, with the stash.
- **Overlays for functions**: 8% more instructions, no time saved – their
  keys compare by value, and reading through the changes cost more than
  the copies.
- **Coarser takes in a layer** (64 to 1,024 states a take, so a state's
  successors are expanded by one thread): no change. The counters fought
  over belong to long-lived sub-values every state shares, not to
  siblings.
- **The liveness passes on the threads**, the day before: no gain; the
  product graph is the cost.

## Correctness

Every change: the three crates' 1,036 tests, their doc tests, rustdoc
with warnings denied, clippy with the workspace's flags, the ten script
gates. Each fix and each optimisation with an observable property has a
test TLC 2.19 pins first, shown to fail without it. The corpus: after the
hoisting, 502 cells against the earlier pass – 453 output digests
identical, none different, the rest undecided both times, no audit
refusal; after the overlay, 526 cells (mutants included) against the build
without it, every output identical. The liveness cells of the corpus hold
still under the facts-by-enumeration audit.

## Against TLC, on a quiet machine

Twenty-five cells, the ones TLC takes longest on; the tools alternate per
cell on the same cores (TLC on the P-cores with eight workers or one, nixie
on the same cores with eight threads or one), on the final tree. The load
was 3 when the run began and 40 when it ended – the machine is shared – so
each pair shares its conditions and the sums are indicative. Distinct
states agree on every cell; `generated` differs by 5–9% by #238's
convention. Two runs timed out at 1,500 s under the load (TLC on the
largest cell with one worker; nixie on the record-heavy cell with one
thread) and are left out.

At **eight**: TLC's wall 1,626 s over the 25 cells, nixie's 1,001 s
(0.62); **median 0.31 of TLC's wall, 0.38 of its CPU**; faster on 22.
Without the record-heavy family's three cells: 1,470 s against 383 s
(0.26).

| cell (distinct states) | TLC wall | nixie wall | nixie / TLC |
|---|---:|---:|---:|
| 2,520,891 | 286 | 26 | 0.09 |
| 627,052 | 158 | 37 | 0.23 |
| 1,166,912 | 149 | 44 | 0.30 |
| 585,861 | 140 | 49 | 0.35 |
| 81,816 | 116 | 6 | 0.05 |
| 350,589 | 105 | 34 | 0.32 |
| 234,305 | 82 | 41 | 0.50 |
| 36,641 – the record-heavy model | 69 | 426 | **6.2** |
| 454,665 | 60 | 19 | 0.31 |
| 50,021 – the same family | 53 | 109 | 2.1 |
| 58,056 – the same family | 34 | 83 | 2.4 |

At **one**: TLC's wall 4,110 s over 23 cells, nixie's 1,560 s (0.38);
**median 0.33 of TLC's wall, 0.31 of its CPU**; faster on 21. Without the
family's two: 3,515 s against 1,058 s (0.30).

| cell (distinct states) | TLC wall | nixie wall | nixie / TLC |
|---|---:|---:|---:|
| 81,816 | 552 | 20 | 0.04 |
| 50,021 – the record-heavy family | 404 | 216 | 0.54 |
| 585,861 | 387 | 130 | 0.34 |
| 1,166,912 | 364 | 142 | 0.39 |
| 234,305 | 276 | 90 | 0.33 |
| 627,052 | 247 | 100 | 0.40 |
| 350,589 | 236 | 96 | 0.41 |
| 58,056 – the same family | 191 | 286 | 1.5 |
| 63,745 | 174 | 17 | 0.10 |
| 476,690 | 44 | 43 | 0.98 |

The day before, under a load of 40 to 60, eight threads took a median 0.31
of TLC's wall on eleven heavy cells and one thread 0.51 of its CPU on
eighteen; the record-heavy family was at 16 and 7. The numbers are
consistent, and the family's one thread improved most: the overlay.

## What is left

- **Counting references.** The overlay removed it from records; functions
  and the reads of values still clone and drop, each an atomic change to
  a line every thread holds. The record-heavy cell is 6.2 times TLC's wall
  at eight threads and uses 2.4 times one thread's CPU to get there. What
  would end it is a value whose parts are indices into a pool the run
  owns – no reference counts at all, as a checker with a garbage collector
  has none – which is a redesign of `Value` across every engine, not an
  optimisation of this one. The control experiment above says it is worth
  the eightfold.
- **Fairness guarded by a state predicate in `SPECIFICATION`** –
  `RestartIsOwed => WF_vars(Restart)` – is refused by design (§3.6); the
  per-state `assumed` fact is where it would live. Seven cells of the
  corpus.
- **The composition's cells** (a property through a named instance whose
  body is a spec-as-property), the day before; and a property with more
  temporal nodes than the product is built for (one cell).
- **The memo tables' memory**: ~750 MB on one cell; a compact key would
  cut it by 40%.
- The biggest cells (11 M and 4 M states) were not run to the end in a
  pass; `--workers` still defaults to one.

## What this study does not show

Wall-clock under load; the cells the passes did not reach; the corpus as
it moves after its commit. The instruction counts are exact for the
builds they were taken on (unoptimised, for speed of iteration: an
optimised build executes fewer of them, in the same proportion).
