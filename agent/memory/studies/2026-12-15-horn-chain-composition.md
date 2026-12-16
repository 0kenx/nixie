# Composing a chain of single-use Horn predicates: the round cap and the cubic scan

> **Study** – dated 2026-12-15; issue #222, one of the tracking issue's
> additional targets.  What it costs to compose a straight-line HORN chain,
> why the cost grew faster than the chain, and what a quieter composition is
> worth.  `main` at `7f4a0484` is the base.

## Question

A chain of n edges, `P₀(0)` and `Pᵢ₊₁(x + 1) :- Pᵢ(x)`, with a query at the
end: the issue measured 291 M / 1.13 G / 4.49 G instructions at 16 / 32 / 64
edges against 6.17 M for the same input collapsed to one affine edge, and
set `< 50 M` at 64 edges as the target, with scaling to be checked through
256.

## What was already there

`nixie-spacer/src/pdr/preprocess.rs` composes single-use helpers exactly
(`inline_non_recursive`): a non-recursive predicate with one definition and
at most 24 uses is inlined into every caller, one predicate per round, and
afterwards `elim_local_equalities` resolves the wiring equalities.  On the
chain that yields one query rule whose constraint folds to `false` at every
n ≤ 64 (a dump of the preprocessed rules says so): PDR has nothing to
search, and the cost is the composition's own.  The hand-composed input
costs 2.9 M; the chain cost 37.9 M at 64 edges.

## Two causes

**A cubic scan.**  `pick_inline_candidate` runs once per round and asked, of
every predicate, whether it lies on a cycle – one depth-first search per
predicate.  On a chain of n helpers that is O(n²) per round over n rounds.
Pinned to one P-core on a quiet host, 49 ms of the 54 ms at 256 edges.

**A round cap one halving short.**  `MAX_INLINE_ROUNDS` was 128; a round
consumes one predicate's definitions, so a chain of 128 edges needs exactly
128 and 256 needs 256.  At 256 the loop stopped with half the chain in place,
and PDR then solved the other half: 19 G instructions, the profile all
`check_and_block_queries → probe_rule → run_cdcl_t_round`.

## The change

The scan computes the cyclic predicates once per round (Tarjan's components:
two or more members, or a self-loop), and the cap is 16 384 – a safety
valve, since a round strictly shrinks the rule set.  Nothing else moves: the
same candidates in the same order, the same `inline_at`, the same rules out.
Every system that composed within 128 rounds composes to the identical rule
set.

| edges | base | composed | base at the issue's commit |
|---:|---:|---:|---:|
| 16 | 6.59 M | 6.49 M | 291 M |
| 32 | 12.5 M | 11.5 M | 1,132 M |
| 64 | 37.9 M | 29.1 M | 4,487 M |
| 128 | 164 M | 93.7 M | |
| 256 | 18,956 M | 345 M | |
| 512 | 1,283,825 M | 1,317 M | |
| 1024 | `unknown` past 300 s | 5,115 M | |

Instructions, user mode, one P-core; the unsafe polarity (`>=` at the query)
within 1 % of each row.  One rule after composition at every size.  The
target is met at 64 (29 M); the growth stays quadratic (× 3.7 per doubling):
each round still scans the rule set and substitutes into the definition it
has accumulated so far.

**A third change, withdrawn.**  `inline_at` renames every variable of the
definition at every round, so the accumulated constraint is rebuilt whole
each time: the term arena grew quadratically (27 k terms at 128 edges).
Renaming only what a caller's names could capture made the arena linear
(16.5 k at 1,024) and took 7–15 % off the long chains (4.4 G at 1,024).  But
it renames no variable that does not collide, so every composed rule on
every input comes out with different variable names than before, and PDR's
queries over it shift.  A change that moves every trajectory needs seeds
and a matched null to be judged (`spec/system/measurement.md` §3), and the
gain it buys is past the target; it is not landed, and the measurement is
written down here for whoever takes it up.

## The corpus

**The preprocessed systems are identical.**  The clock-free comparison: a
digest of every rule after preprocessing, printed by an instrumented build of
each arm, over the 2,970 tasks of the three tracks.  2,866 digests are the
same and none differs; the other 104 (the large `sally/oral_messages` tasks
and their like) run zero inlining rounds on both arms, so their systems are
the same by construction – the inlining loop exits on its first scan, and
nothing else in the pass changed.  1,352 tasks inline something; the deepest
composition on the corpus is 48 rounds.  No corpus task comes near the old
cap, so on the corpus the change is inert, and what it buys belongs to
chains like the issue's.

**Verdicts, interleaved.**  Both arms per task back to back, order
alternating, 30 s, the host at load 60–140 for most of the run (another
project's builds): 2,946 of 2,970 the same verdict, no decisive flip, 8 gains
and 16 losses all at the cap or at `unknown`'s edge, base 2,272 solved and
composed 2,264, wall geomean 0.985 over the 1,726 tasks both solved in over
50 ms, and no answer that contradicts a validated expected verdict.  A first
comparison that was not interleaved – base on a quiet host, composed at load
80 – read 101 losses and a 3.9× wall ratio; alone, those tasks take the
same time on either arm.

**Why the counters cannot arbitrate it here.**  386 of the 2,274 tasks both
arms finished print different counters – and the same binary differs from
itself: `aeval-unsafe/s_split_32_000`, three runs of the base, 2,317 / 2,180
/ 3,654 SMT queries.  PDR's Houdini phase is bounded by a 40 ms wall-clock
deadline (`pdr.rs`, `houdini_deadline`), so how many of its queries a run
gets is a function of the host's load, and the search after it follows.  On
a loaded host neither arm's counters measure the change; on a quiet one
they are stable, and the preprocessed systems are what to compare.

An observation from the same runs: two `oral_messages` tasks spend their
two minutes and 11 GB before PDR starts, in `elim_local_equalities` over
three huge rules.

## Tests

`nixie-spacer/src/pdr/tests.rs`: a 64-edge chain composes to one rule with
no predicate left to search over, both polarities; a 256-edge chain composes
too (130 rules remain with the old cap: the pin fails without it); a
definition whose variable names the caller shares is renamed (a capture
would read the reached query `sat`); a contradictory intermediate guard ends
the chain and a true one does not; a helper used twice composes away while a
recursive predicate beside it stays.  `pdr/preprocess_tests.rs`: the
component scan against a reference search on a 200-edge chain with a back
edge, self-loops and disjoint cycles, and 300 pseudo-random graphs.

## Reproduction

```sh
python3 - > chain.smt2 <<'PY'
n = 64
print("(set-logic HORN)")
for i in range(n + 1): print(f"(declare-fun P{i} (Int) Bool)")
print("(assert (forall ((x Int)) (=> (= x 0) (P0 x))))")
for i in range(n):
    print(f"(assert (forall ((x Int)(y Int)) (=> (and (P{i} x) (= y (+ x 1))) (P{i+1} y))))")
print(f"(assert (forall ((x Int)) (=> (and (P{n} x) (> x {n})) false)))")
print("(check-sat)")
PY
taskset -c 5 perf stat -e cpu_core/instructions/u nixie chain.smt2
```
