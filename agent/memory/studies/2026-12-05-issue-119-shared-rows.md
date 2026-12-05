# Study · Issue #119: the temporal tableau rows that repeat, and the trie that shares them

**Study** – 2026-12-05, on `perf/125` past #107 (issue #125's fifth block).
Issue #119 asked to count, on existing proofs, how many of the product's
`Step` rows repeat another edge's row before deciding to compute a row
once per distinct observation of the property; the count, the control, and
the implementation it justified are here.  The rows landed in the same
block.

## Question

The unbounded prover's product (`product`, `nixie-tla-check/src/bmc/prove.rs`)
gives every state edge a row over every assignment of next values, and
computes each row by walking the property's tableau (`local`: one walk per
temporal node's operand and one for the root, per assignment).  Leaf
answers were already memoised per edge; the walks were not shared.  How
many rows repeat, and what does sharing them buy?

## Method

`Bmc::product_stats()` reports a build: edges, temporal nodes, rows
(`edges × 2^m`), distinct rows by exact contents, leaf evaluations and
tree walks.  Two subjects read it:

* `examples/provecheck.rs` runs the unbounded proof on every module of the
  `tlaplus-examples` and `apalache` corpora (907 modules; 435 ran a proof,
  88 built a product), proving the configuration's first `PROPERTIES`
  entry or else an invariant as a state property, `NIXIE_PROVE_LIST=1`
  for one line per module.
* A synthetic family of large products, `Synth.tla`: three counters over
  3 000 states (`x' = (x+1) % N`, `y' = (y+2) % N`, `z' = (z+7) % N`, 6 000
  edges with the stuttering steps) and six liveness properties of 2 to 8
  temporal nodes (`P1`–`P6`: `[](<>Even) /\ [](<>Hot) /\ ...`).

## The numbers

The corpus's proofs are small: at most 499 edges (`y2k`), at most 2
temporal nodes, 3 072 rows over the 88 products of which 97 distinct
(3.2 %).  The repeats are near-total wherever there is a product:

| module | edges | m | rows | distinct |
|---|---:|---:|---:|---:|
| `y2k.tla` | 499 | 0 | 499 | 1 |
| `clean.tla` | 161 | 1 | 322 | 1 |
| `APclean.tla` | 161 | 0 | 161 | 1 |
| `Consensus.tla` | 7 | 1 | 14 | 2 |
| `TestInvLabels.tla` | 10 | 0 | 10 | 2 |

The synthetic family is where the walks add up.  Before: walks = edges ×
2^m × (m + 1), up to 13.8 M for `P6`; after: one set per distinct row.

| property | m | rows | distinct | walks before | walks after | instructions | task-clock | peak RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `P1` | 4 | 96 000 | 4 | 480 000 | 320 | | | |
| `P2` | 6 | 384 000 | 4 | 2 688 000 | 1 792 | 22.00 G → 20.65 G (0.94) | 1 768 → 1 717 ms | 55 → 52 MB |
| `P6` | 8 | 1 536 000 | 8 | 13 824 000 | 18 432 | 29.21 G → 22.34 G (0.77) | 2 269 → 1 995 ms | 146 → 129 MB |

Whole-process instructions, verdicts (`violation`, the same steps),
rows and distinct counts identical on all six; the leaf evaluations (one
per leaf per edge) unchanged, as they must be: the trie asks each edge
for the leaves the reference demanded, no more.  On the corpus's proofs
the change is under the noise: the products are too small for the walks
to show.

## The trie

An edge's row is a function of what its walk observed: the leaves it
demanded, and their answers.  The demand sequence is itself a function of
the tree, the assignment and the answers given so far – the short circuits
fall the same way for an edge that answered alike – so an edge that
answers alike on every leaf a reference edge demanded demands exactly
those leaves and computes the same row.  `ObsNode` keys the rows by that
sequence with repeats dropped (a leaf asked again on the path is answered
by the memo): the root asks nothing, each node asks one leaf, its two
branches are the answers, and a node where the demands end holds the row.
An edge is probed down the trie – each leaf on the path evaluated on the
edge, served from the memo when asked again – and a probe that reaches a
row reuses it; one that runs out of path runs the walk with the demands
recorded and inserts the rest.  A leaf on the path that fails to evaluate
on the probed edge fails on its own walk too, at the same point with the
same message: the path to it is the walk's.

Edge ids are untouched: the successor adjacency, the fairness facts and
the lasso replay all read concrete edges (`succ`, `Facts::taken`,
`Walk::steps`); only `fwd` shares, as `Arc<[Step]>` per edge.

## Soundness pins (`tests/unbounded.rs`)

* a leaf no walk reaches is never asked for (`Guarded == []((<>~AtEnd) \/
  Bad)` where `Bad` is a function set over `Int`, not ground: two
  positions, four edges, one row, four leaf evaluations, twelve walks,
  `Proved`);
* a leaf a walk reaches fails with the walk's message, whether the failing
  edge is the first the builder meets or a later one whose probe asks for
  it – through the evaluator's own `IF` (`Good`) and through the
  tableau's disjunction (`Guarded`), both orders, the same text;
* action leaves are per edge: the staying and the moving steps observe the
  state alike and the action differently, two rows for four edges, four
  evaluations, eight walks.

## Finding on the way

`GoodOrMoves == [](IF AtEnd THEN Bad ELSE Moves)` is violated by the
stuttering loop in the first state, and the search answers `Unknown("a
cycle with one position needs a self-loop")` – on the base build too.  At
`bits` = 1 the entry `w` is reached through a second position and the
one-position cycle has no self-loop edge valid at those bits; `assemble`
fails, and `search` propagates the failure with `?` although a walk was
already found at other bits.  A completeness gap (a violation reported as
unknown), recorded in the block's handoff as the next finding; the pin
asserts the rows and that the outcome is not `Proved`.
