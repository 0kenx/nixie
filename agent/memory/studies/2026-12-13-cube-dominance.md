# Pruning a POB cube's implied literals does not shorten the sat walk

> **Study** – dated 2026-12-13; inputs: `extra-small-lia/count_by_2_000.smt2`
> and a 160-task sample of `LIA-Lin`, `main` at `62689905` and the change
> below, run paired. Nothing behavioural landed from it; the change was
> reverted. It takes the first lead of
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
single-bound widening the global guidance module was written for, and which
`count_by_2` shows it does not fire on. That is where this class's next
lever is; the cubes should be left as they are.
