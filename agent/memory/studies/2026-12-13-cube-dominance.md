# Two attempts on the sat walk: pruning a POB cube's implied literals, and widening along its ray

> **Study** – dated 2026-12-13; inputs: `extra-small-lia/count_by_2_000.smt2`
> and a paired sample of `LIA-Lin` and `LIA`, `main` at `62689905` and the changes
> below. Nothing behavioural landed from either; both were
> reverted. The first takes the lead of
> `2026-12-12-smt-fixed-equality-gap.md` and closes it.

## Question

The first study found the `LIA-Lin` sat walk (the largest unsolved class)
descending level by level toward a long counterexample, and its POB cubes
accumulating literals: "a cube of depth `d` carries `O(d)` literals, so the
walk is cubic in the counterexample's length". Is that where the time goes?

## Finding

**The accumulation is real.** `count_by_2` with
`RUST_LOG=nixie_spacer::pdr=trace`: cube size grows linearly with depth –
3 literals at depth 0, 15 at 12, 39 at 36, 67 at 72 – and a deep cube is
almost entirely redundancy on one pair of variables:

```
y >= x + 1, x + 3, …, x + 15      y <= x + 16      x <= y + 111, 109, …, 17
```

of which `y >= x + 15 ∧ y <= x + 16` implies the rest. In 20 s the task
reaches level 73 with 2 600 POBs and 19 039 SMT queries.

**The rule.** Each literal normalizes (the global guidance's parser: `a · x
<= b`, strictness folded for integers, an equality as its two bounds); per
direction vector the strongest form is the smallest `b`, strict before
unstrict at the same `b` (`x < y + 17` implies `x <= y + 17`, not the other
way round). Two passes: find the strongest form per direction, then keep a
literal only when it holds the strongest form of a direction no earlier
literal holds. A single greedy pass keeps the weakest bound of a stack,
because nothing precedes it. Exact: every removed literal is implied by a
kept one, and the unit tests that fixed the two mistakes above also caught
the rewrite dropping the literals the parser declines (a Boolean, a
disequality) – which would have been unsound.

**It does not help.** Applied in `extract_cube` (every consumer) and at
both sites that create a POB:

| `count_by_2`, 30 s budget | `main` | pruned |
|---|---:|---:|
| level reached (time) | 73 (20 s) | 96 (30 s) |
| levels per second | 3.65 | 3.20 |
| POBs | 2 600 | 4 600 |
| POBs per level | 36 | 48 |
| SMT queries | 19 039 | 31 191 |
| queries per level | 261 | 325 |

The queries get cheaper and more numerous: a pruned cube covers more
states, is harder to block, and spawns more children.

Paired against `main` on 160 `LIA-Lin` tasks `main` solves: 158 solved,
**2 lost** (`aeval-benchmarks/multi-phase/s_split_31`, `sat` in 0.25 s →
`unknown`; `vmt-chc-benchmarks/ctigar/dillig07.c`, 1.3 s → the limit),
0 gained; time ratio median 0.90–1.07 in every size bucket.

**Why.** The redundant literals are what generalization works from. On
`s_split_31` (3 of 3 runs on each binary) `main` proves the task in 16
levels with 122 POBs and 123 lemmas; with pruned cubes it emits one lemma
per POB and gains one level per POB – 1 599 lemmas at level 57 – and never
converges. MIC and model-based projection drop literals from a cube; a
cube that no longer carries them yields a weaker lemma.

## Conclusion

The walk's cost is not the cube's size. It is that each level yields a
lemma one constant further (`C >= A + 128`, then `+126`, …): the
single-bound widening the global guidance module was written for. The cubes
should be left as they are. What that widening does on this task, and why
the task still resists, follows.

## Why the widening never fired – and why firing it is not enough

With a `tracing` probe in `run_global_guidance`: every lemma of
`count_by_2` is a one-literal cube that the guidance parses, the history
holds the shifted siblings, and `conjectures` is empty every time. For a
one-literal cube the single-bound case has two proposals, the `Init`
boundary and its midpoint, and both need a cached `Init` model
(`init_models`, empty throughout this run – `itp2` has no initial rule, and
`itp1`'s are never cached here). The third, dropping the bound, needs a
second literal. So the module stays silent on exactly the shape it names.

Its ray needs no `Init` model. Implemented and measured, then reverted: the
lemma's own bound, just proven, and the shift per level bracket the
inductive frontier; double along the shift while inductive, bisect the
first failure. On `itp1` it does what it should – from `a < b + 126` at
level 4: `+ 122`, `+ 114`, `+ 98`, `+ 66`, `+ 2` inductive, `− 126` not;
bisected; `a < b + 2`, the invariant, in thirteen checks where the walk
takes sixty-four levels.

Three things make that worthless here:

- **`itp2`'s series runs the other way** (`b <= a + 2`, then `+ 4`, `+ 6`,
  …): its frontier lies behind the start, and the lemma's own bound is not
  inductive one level up, so there is no bracket.
- **The task needs a parity invariant.** Both counters step by 2 from an
  even start; the query is reached only at an odd intermediate value, and
  excluding each of those is one lemma per value, ~128 for each predicate.
  Eldarica (20.7 s) and z3 manage that because each of their levels stays
  small. Here every level re-derives the earlier lemmas, so POBs per level
  grow with depth (36 at level 73, 48 with the pruned cubes), and ~80
  levels exhaust 30 s. That growth is this class's real cost.
- **Guidance is a bet on the trajectory.** Paired against `main`: on 200
  solved `LIA-Lin` tasks 200 = 200 with medians 0.88–0.97; on 48 unsolved
  ones the same three solved and no flip; and on 120 `LIA` tasks one loss,
  deterministic (3 of 3): `hcai-bench/svcomp/O0/O0_Ackermann04…`, `sat` in
  0.64 s on `main` (16 levels, 94 POBs), the limit on the branch – the
  exploration accepted 22 guidance lemmas in two seconds, each sound and
  pushable, and steered the search onto a worse path.

Where this class's lever is: the per-level cost – why a lemma proven at
level `k` is re-derived at `k + 1` instead of pushed – and, for the
counters, an invariant the linear frames cannot express.
