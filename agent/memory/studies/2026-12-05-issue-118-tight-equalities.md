# Study · Issue #118: the equalities the tight difference constraints prove in batches

**Study** – 2026-12-05, on `main` at `f1de2fe5` (issue #125's sixth
block).  The arithmetic/EUF combination groups the shared terms by model
value and probes candidate pairs for entailment with two simplex checks
each, under a 256-pair cap on the model-equal pass.  Issue #118 observed
that active non-strict difference constraints expose a class of provable
equalities directly – a closed cycle of `≤` bounds – and asked for them in
batches from a tight graph.  Landed.  The reproducer and its controls are
`bench/arith_tight/` (`gen.py`); the counters are on `--stats` (`; stats
combine:`).

## The reproducer

`x₀ ≤ x₁ ≤ … ≤ xₙ₋₁ ≤ x₀`, the `xᵢ` as UF arguments, `f(x₀) ≠ f(xₙ₋₁)`,
QF_UFIDL, whole-process instructions through the CLI on core 3:

| n | before | after | ratio | probes before → after | equalities from the graph | atoms in their explanations |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 4.39 M | 3.69 M | 0.84 | | 7 | 50 |
| 16 | 7.56 M | 4.55 M | 0.60 | | 15 | 226 |
| 32 | 25.4 M | 6.54 M | 0.26 | | 31 | 962 |
| 64 | 130 M | 11.5 M | 0.088 | | 63 | 3 970 |
| 128 | 852 M | 29.5 M | 0.035 | | 127 | 16 130 |
| 256 | 7.34 G | 112 M | 0.015 | 0 → 0 | 255 | 65 026 |
| 512 | **73.7 G, 4.4 s** | **630 M, 46 ms** | 0.0086 | | 511 | 261 122 |

The verdict was right before and after (`unsat`; one conflict, two
decisions).  The cost was the candidate pass: the care graph puts every
adjacent pair in, the model-equal pass adds up to 256 more, and each
surviving pair cost two simplex checks over a tableau of n rows – a cubic
term, n candidates × n rows per round, measured ×6.5, ×8.6 and ×10 per
doubling from 128 to 512.  Buckets below the cap (n ≤ 23, where the
model-equal pairs all fit) and above it behave alike because the care
graph's adjacent pairs alone already carry the cubic term.

## What landed

One tight graph per combination round, before the candidate loop:
`TightGraph` (`theory_manager/tight_equalities.rs`) over the active
non-strict difference constraints – a `≤` atom that is true, or a `>` atom
that is false, `x − y ≤ c` with two variable terms of coefficient ±1, not
an equality's `Le` placeholder – keeping the edge `y → x` when the
arithmetic solver's current point `p` has `p(x) − p(y) = c`.  Tarjan's
components on the tight edges; per component, lazily, a forward and a
reverse tree from the first queried node.  A candidate pair the graph
places in one component at one potential is merged with the two tree paths
between its ends as its explanation (the path `x →* y` gives
`y − x ≤ p(y) − p(x) = 0`, the path back `x − y ≤ 0`), recorded under the
tag the conflict expansion reads.  A pair the graph does not prove falls
through to the probe, counted (`equal_probes`).

The graph is rebuilt every round from the facts active *now*: an edge
whose atom is popped or flipped is not collected, so the equality leaves
with it (`popping_the_closing_edge_withdraws_the_equality`).  A nonzero
offset within a tight component is a fixed difference, not an equality –
`x₀ − x₁ ≤ 1 ∧ x₁ − x₀ ≤ −1` leaves `f(x₀) ≠ f(x₁)` satisfiable; equal
potentials in disconnected components justify no merge (`an_unrelated_
same_valued_variable_is_not_merged`); a one-way chain at equal potentials
proves nothing even though the model puts every member at one value
(`a_one_way_chain_proves_no_equality` – the "accidental model equality").

## Measured, before → after

| script | before | after |
|---|---:|---:|
| chain (the control: sat, nothing to prove), n = 8 / 16 / 32 / 64 | 4.94 M / 7.52 M / 15.9 M / 55.6 M | 4.97 M / 7.57 M / 16.0 M / 55.7 M (1.003: two graph builds per check, 15–127 edges each) |
| cycle with unrelated same-valued variables, n = 8 / 64 | 5.79 M / 133 M | 4.99 M / 13.2 M |
| a tight cycle with a fixed offset | sat | sat, 3 tight edges, no equality |
| the cycle written with negated `>` atoms; the cycle over `Real` (QF_UFLRA); over QF_UFLIA | unsat | unsat, 9 equalities from the graph, 0 probes |

The 25 probe cells: verdicts and counters identical, instruction geomean
1.0008.  The remaining cost of the cycle grows ×1.2 → ×5.6 per doubling:
every equality in a cycle depends on all n of its constraints (drop any
one and it fails), so each of the n − 1 merges records an explanation of
up to n atoms – quadratic in n with a small constant, against the cubic
probe it replaces.

## Pins

`theory_manager/tight_equalities/tests.rs` (the graph alone): a tight
cycle proves every pair with two paths; the explanation names the cycle's
own atoms and replays, edge by edge, to a path each way; a one-way chain
at equal potentials proves nothing; a tight cycle with a nonzero offset is
a fixed difference; disconnected components do not merge; an edge that is
not tight at the point is not in the graph; a term without a value, or off
the graph, proves nothing; a 2 000-edge cycle is linear in its edges per
query.  `tests/tight_equalities.rs` (end to end): the closed cycle refutes
the congruence at n = 2 … 200; the one-way chain and the fixed offset stay
satisfiable; the unrelated variable is not merged; popping the closing edge
withdraws the equality; a conflict through the merged class names the
bounds and breaks when the cycle is cut.
