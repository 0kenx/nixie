# On-demand EUF explanations: the reason clause was also a BCP cache

> **Study** – dated 2026-12-13; inputs: `prp-21-28`, `prp-64-49`,
> `prp-8-34` (`QF_LIA/nec-smt`), `gensys_icl001`, `gensys_icl_sk001`
> (`QF_UF/QG-classification/qg6`), `gensys_icl_sk004`, `gensys_icl_sk002`
> (`qg7`), `cs_dekker` (`QF_ANIA/UltimateAutomizer`), z3 4.16.0, nixie
> `e27cb87a`. It answers #146's proposal with a measurement: nothing
> landed, and the WIP is kept in the stash
> `wip-146-on-demand-euf-explanations`.

Study for [#146](https://github.com/0kenx/nixie/issues/146), 2026-12-13.
The branch starts at `e27cb87a` (main after #177).

## What was built

Three pieces, each sound and each tested in isolation:

1. **A parent-pointer proof forest** in `nixie-theories/src/euf/solver/`
   (Nieuwenhuis & Oliveras, RTA 2005). It replaces the adjacency-list
   forest and its bottleneck (minimax-stamp, then hop-count) Dijkstra
   search, the per-search `dist`/`parent`/`visited`/`seen_gen` tables and
   the 1,024-entry LRU explanation cache. Each merge re-roots the losing
   tree's proof tree and attaches it under the winner's endpoint; `pop`
   replays `(src, old_root)` pairs in LIFO order. An explanation is a
   lockstep lowest-common-ancestor walk, O(dist(a, lca) + dist(b, lca)),
   with no heap. `nixie_core::lru_cache` lost its only cross-crate
   consumer and became `pub(crate)`.
2. **`TheoryCheckResult::LazyPropagated(Vec<Lit>)`** and
   `TheoryCallback::explain_propagation` in `nixie-sat`.
   `TheoryManager::drain_forced_eq_atoms` records an O(1)
   `LazyEqJustification` (an equal pair, a captured disequality witness, or
   a captured value-apart witness) per forced equality atom instead of
   walking the proof forest at propagation time. The SAT core asks for the
   antecedents only when analysis, minimization, shrinking or core
   extraction resolves on the literal (#177 made those three resolve
   through `Reason::Theory`). A re-level step handles an unconditional
   (empty-antecedent) fact that is the last literal at the conflict level.
3. **`TheoryCallback::records_lemmas`**, so the per-propagation lemma
   clause is built only in certified or proof mode.

The EUF tests (congruence, commutative, transitivity, value conflict, pop
restoration) and the new SAT-level tests pass. A 270-cell differential
agreed with Z3 on every solved cell with every model valid.

## Why it did not land

The issue's acceptance asks for instructions at most 0.75× on
`prp-21-28` and "the same" on the QG cells. Measured at a fixed conflict
budget against `e27cb87a` (release, pinned to a P-core,
`perf stat -e cpu_core/instructions/u`):

| Cell | Budget | Base | Candidate | Ratio | Counters |
|---|---|---:|---:|---:|---|
| `prp-21-28` | 3,000 conflicts | 87.4 G | 44.1 G | 0.505× | decisions 296 K → 235 K |
| `prp-64-49` | 3,000 | 175.1 G | 171.6 G | 0.980× | identical |
| `prp-8-34` | 3,000 | 19.3 G | 18.3 G | 0.950× | identical |
| `gensys_icl001` | 5,000 | 3.9 G | 8.8 G | 2.26× | `theory_props` 202 K → 363 K |
| `gensys_icl_sk001` | 5,000 | 5.1 G | 6.3 G | 1.25× | `theory_props` 196 K → 228 K |
| `gensys_icl_sk004` | 5,000 | 6.5 G | 13.2 G | 2.04× | `theory_props` 286 K → 513 K |
| `gensys_icl_sk002` | 5,000 | 6.9 G | 13.4 G | 1.95× | `theory_props` 273 K → 494 K |
| `cs_dekker` | default | 51.6 G, `unsat` | 156 G at 15 s, `unknown` | – | 4,241 → 25,525 conflicts at 30 s |

`sk004` and `sk002` no longer answer within 30 s. Under
[`measurement.md`](../../../spec/system/measurement.md) §2 that is a lost
sample, which fails the gate.

Two experiments separate the causes.

- **Forcing the eager propagation path** (keeping only the new forest)
  left `prp-64-49` and `prp-8-34` bit-identical and still moved
  `gensys_icl001` (99 K → 91 K conflicts) and `prp-21-28`. So the forest
  alone changes explanations: the unique tree path is not the
  earliest-derivation path the minimax-stamp search returned, and the
  reason set, and with it the learned clause, differs. The shift is small
  and went both ways.
- **Removing the materialized reason clause** is what costs the QG cells.
  `learn.rs` documents the materialized clause as a BCP cache: after a
  backtrack the two watches re-derive the propagation nearly for free.
  With `Reason::Theory` and no clause, nothing re-propagates the atom
  until the theory re-merges its classes, and the forced-atom queue is
  bounded at 1,024 and re-armed only on a pop. `theory_props` doubling on
  every QG cell is that re-derivation.

Caching the explanations analysis actually resolved (`flush_resolved_lazy_reasons`,
Local-tier clauses after each analysis) recovered `cs_dekker` from 196 G
to 156 G and `gensys_icl001` from 240 G to 90 G at default settings, but
not to the baseline: the ~98 % of propagations analysis never reads are
the ones BCP needs.

The issue's premise ("under 2 % of the explanations built are read")
counts reads by conflict analysis. It does not count BCP, which reads the
materialized clause on every backtrack.

## What a next attempt should measure first

1. **Re-propagation, not explanation.** Instrument how many forced
   equality atoms are re-delivered after each backtrack on `gensys_icl001`
   and `gensys_icl_sk004`. If most propagations are re-derivations of
   atoms forced before the backtrack, on-demand explanation cannot win
   without a re-propagation channel that is cheaper than a clause.
2. **Keep the clause, drop the explanation.** A reason clause whose body
   is filled on first read (a lazily explained clause) keeps the BCP
   cache and defers only the proof walk. That is the design z3 has:
   `th_propagate` records the literal, `explain` is consulted on demand,
   and the propagation is re-asserted from the e-graph on the way down.
3. **Land the forest on its own.** The parent-pointer forest removes the
   heap search, the stamped tables and the cache and is a smaller, clearer
   module. Its trajectory shift is a heuristic landing
   ([`measurement.md`](../../../spec/system/measurement.md) §3): it needs
   the paired 25-cell probe, the perf gate and the 270-cell differential,
   reported per family, before it goes in. The QG shift went both ways
   (`icl001` fewer conflicts, `sk001` more) and is within the band on the
   probe corpus (geomean 0.97×).
4. **The 2–10× conflict gap to z3 on QG** stays open and is not this
   issue's to close.

## Cells

All paths are relative to `smt-lib/non-incremental`.

- `QF_LIA/nec-smt/med/checkpass_pwd/prp-21-28.smt2`
- `QF_LIA/nec-smt/large/bftpd_login/prp-64-49.smt2`
- `QF_LIA/nec-smt/large/checkpass_pwd/prp-8-34.smt2`
- `QF_UF/QG-classification/qg6/gensys_icl001.smt2`
- `QF_UF/QG-classification/qg6/gensys_icl_sk001.smt2`
- `QF_UF/QG-classification/qg7/gensys_icl_sk004.smt2`
- `QF_UF/QG-classification/qg7/gensys_icl_sk002.smt2`
- `QF_ANIA/UltimateAutomizer/cs_dekker_true-unreach-call.i.smt2`
