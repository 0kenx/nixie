# Study · Issue #112: strong-fair cycles decided by pruning, before the restrictions

**Study** – 2026-12-05, on `perf/125` past #119 (issue #125's fifth block).
Issue #112 asked to replace the lasso search's enumeration of
strong-fairness restrictions (2^k of them per temporal assignment; a
decline past k = 16) by a pruning of components, without changing the
witness reported.  The algorithm, its differential, and the counters it
bought are here; the change landed in the same block.

## The search as it was

For each assignment `bits` of the temporal nodes' values and each subset
`mask` of the strong-fairness instances, the components of the states that
enable none of the subset's instances, and the shortest fair lasso through
one that meets every obligation.  Sixteen instances: 65 536 component
computations per assignment; seventeen: `Unknown` by name, before looking.

## The pruning

A strong-fairness instance assumed in a component and never taken inside
it must never be enabled on a fair cycle of that component: its enabling
states leave, the remainder is split into components again, and so on
until every instance left has a taken edge inside or no enabling state
there (`fair_components`).  Two facts make the pruning a filter for the
restriction search rather than a replacement:

* a restriction's component survives the pruning – its states are never
  removed, since each removal touches either an instance the restriction
  avoids (no enabling state in the component) or one with a taken edge in
  the component (and so in every superset) – and the temporal
  obligations, the weak fairness and reachability only get harder to meet
  on a subset; so an assignment with no pruned component meeting them
  carries no lasso, and the restriction search skips it;
* the shortest lasso is not among the pruned components in general (a
  restriction may avoid an instance that *is* taken inside, cutting a
  shorter cycle), so where a lasso exists the restriction search runs as
  before and picks the witness, unchanged.

Past sixteen instances the restriction search does not run; the pruned
components are the candidates and the lasso is one fair witness, not the
shortest.

## Differential

`examples/fairdiff.rs`: seeded random machines – 1–6 states, an edge set
of named actions, each weakly fair, strongly fair or unassumed, and one of
three eventual properties – proved with `Bmc::set_fair_cross_check(true)`,
which runs the restriction search beside the pruned one over *every*
assignment and compares the lassos (positions, steps, cycle start); a
disagreement is `Unknown` by name.  Every reported lasso is replayed by
the evaluator as every proof's is.

| seeds | outcomes | disagreements | restrictions tried | restrictions skipped |
|---:|---|---:|---:|---:|
| 4 000 | 1 991 proved, 2 009 violations (all with a replayed lasso) | 0 | 58 376 | 1 586 036 |
| 20 000 | 9 940 violations, the rest proofs | 0 | 270 940 | 8 403 236 |

96.5 % of the restriction search's work is skipped; the component
computations (541 895 for 20 000 machines, with the cross-check's own)
and the 37 103 removed states are its cost.  The corpora's 435 unbounded
proofs (which declare little strong fairness): verdicts identical,
103 restrictions tried and none skipped.  Peak memory unchanged.

The seventeen-instance ring (`Ring18`: 17 strong steps and one weak, so
only the ring itself is a fair cycle): `[]<>(x = 0)` proved on 18 states,
`[]<>(x = 18)` violated at step 35 – both `Unknown` by name before.

## Pins (`tests/unbounded.rs`)

The shapes of the differential, each with the cross-check on: an enabling
state only on the prefix (mixed WF/SF, the prefix passing through the
pruned state to its lasso); a fair subcycle `{0, 1}` inside an unfair
maximal component `{0, 1, 2}` (the strongly fair step leaves for a state
with no way back), with the loop at that state the other fair cycle; and
the seventeen-instance ring's proof and counterexample.
