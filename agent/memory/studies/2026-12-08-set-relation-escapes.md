# Two set relations the reduction never stated – a pair with no element, and a subset written the other way round

Study – 2026-12-08, issue #194, on `main` @ `8d8f4d29`, release binaries, a
20-core host shared with other work.

## The question

```smt2
(declare-fun p () (Set Int))
(declare-fun d () (Set Int))
(assert (and (= p (as set.empty (Set Int))) (= (as set.empty (Set Int)) d)))
(assert (not (= (as set.empty (Set Int)) (set.inter p d))))
```

is unsat. `nixie` answered `unknown` from the file and `sat` through the
incremental API, with a model of three empty sets. In TLA+ it is an
invariant `p \cap done = {}` over two sets that start empty: `Unknown` at
every length, a counterexample that did not replay.

## The first hole: no element to state the relation at

The reduction (`solver/set_theory`) states a pair's relation at elements:
agreement at each one when the pair is equal, and an *escape* when it is
not – a fresh witness, or, for a pair both of whose sides are confined to
known lists (issue #49), one of the pair's own candidates. The loop that
emits both began

```rust
let Some(elems) = elements.get(&es).cloned() else { continue };
```

A fresh witness is itself an element, so the list is only ever missing for
a confined pair with **no candidates**: two sets pinned empty, in a problem
that names no member at all. Its escape clause is `(or (= a b))` – the
bare equality – and the `continue` skipped it. The atom was free. The same
line stood in front of the subset relation.

## The second hole: a subset is directed, the pair list is not

Found by the fuzz below, in the cases the first fix left `unknown`:

```smt2
(assert (= (as set.empty (Set Int)) p))
(assert (not (set.subset p (as set.empty (Set Int)))))
```

A pair is witnessed once, whichever way round it is first written, and the
subset's escape looked its witness up by the *ordered* pair. Written the
other way round from the equality (or from the converse subset) it found
none and was owed nothing. The equality's fresh element cannot serve both
directions – two incomparable sets need an element on each side, and one
element asked to be in `a \ b` and in `b \ a` is a contradiction – so a
reversed subset now gets a witness of its own, named after the ordered
pair; a confined pair's candidate list reads the same either way.

This one is not confined to empty sets. `b = a`, `x \in a` and
`~(a \subseteq b)` was `unknown` from a file, and so was the frame condition of the
ranking proof's `Shrink` model – `{1, 2, 3} = todo` beside
`~(todo \subseteq {1, 2, 3})`, kept through `set.minus` – which
`tests/ranking.rs` had recorded as "where the set solver stops". With the
first fix alone that condition came back **refuted** (a false claim about
a reachable state, inside an `Unknown` outcome): the first hole had been
ending the query early, and closing it let the search run on into the
second. With both, the containment is proved and the proof stops one
condition later, at the action's skolem witness.

## The model's side

The set model verified what the core committed *true* – equalities,
subsets, memberships – against the values it synthesized, and nothing the
core *denied*, so three empty sets were published beside the assertion
they falsify. A denied equality whose two values are one set, or a denied
subset that holds in them, now declines the sort like any other mismatch.
With the reduction fixed nothing reaches the check; with the first fix
taken out it fires on the issue's query (`[set-model] declined: … is
denied`). It does not change the verdict – the declined sort leaves the
sets unassigned and the answer stays what the core said.

## The fuzz

`bench/differential/set_venn_fuzz.py`: three set variables, `{}`,
union / intersection / difference to depth two, `=` and `set.subset` in
both polarities under `and` / `or`, some variables pinned empty; in
`elems` mode two `Int` variables as members and singletons. The oracle is
brute force – without cardinality, a model exists iff one does with each
of the seven Venn regions holding at most one anonymous element – so no
reference solver is involved (z3 4.16 does not read `set.empty`; cvc5 is
not on this host).

1,000 seeds a mode, the CLI, 30 s a case:

| mode | binary | sat → `sat` | sat → `unknown` | unsat → `unsat` | unsat → `unknown` | wrong |
|---|---|---:|---:|---:|---:|---:|
| `free` | `main` @ `8d8f4d29` | 503 | 23 | 404 | 70 | 0 |
| `free` | the first fix alone | 503 | 23 | 468 | 6 | 0 |
| `free` | both | 503 | 23 | 474 | **0** | 0 |
| `elems` | `main` @ `8d8f4d29` | 546 | 6 | 437 | 11 | 0 |
| `elems` | both | 547 | 5 | 448 | **0** | 0 |

Every unsatisfiable case is decided. The CLI was never wrong, on either
binary: a free atom's `sat` reached it as `unknown`. Through the API
(`Solver::check`) it did not always: of the nine tests added or changed
with the fix, run against the unfixed solver, three fail with `Sat`, four
with `Unknown`, and the two TLA+ ones with the `Unknown` outcomes above.
That `Sat` is what the TLA+ checker read back and could not replay.

## What is left

* The satisfiable cases still `unknown` (23 and 5) are the model's, not
  the reduction's: the search ends `sat` and the synthesized sets do not
  certify. The smallest – `~(q \subseteq p)`, `q = q \cup p`,
  `r # p \cup r` – leaves `q` unassigned. Filed separately.
* `tests/ranking.rs`'s `Shrink` proof now stops at
  `` `t#2!skolem1@2` has no term one transition later ``: the progress
  rule has no reading of an action's skolem witness.

## Verification

`cargo nextest run --workspace --all-features --lib --bins --tests` at the
landing commit; the 253-cell Apalache parity bench, `main` @ `8d8f4d29`
against the change, per cell; `bench/perf_gate/run_gate.sh`. The results
are in the landing commit's message.
