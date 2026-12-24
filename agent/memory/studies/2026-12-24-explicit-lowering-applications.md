# The explicit search: an application is lowered once under one set of values

**Date:** 2026-12-24
**Branch:** `perf/tla-lowering-applications`, on `main` at `22ec8646` (0.4.9)
**Engine:** `--engine=explicit` (`nixie-tla`'s lowering, for every engine
that evaluates; the SMT encoder's lowerer is untouched)

## The question

With the checks and the steps kept by what they read (#302, #306, #310,
#321), the largest fixed cost of a run is the lowering. `Syscall`, the model
of the private corpus with the most properties, spends 21 G instructions
before its first state; the `paper` models 22 to 36 G – on a cut at 20,000
states more than the search of the first 14,000 of them.

Inlining lowers a definition's body at every application of it. Hash-consing
(`lower/shared.rs`) makes the *result* small, and `Canonical` merges the
copies afterwards, but the walk is made every time. A probe on the
applications of the `Syscall` and `Product` configurations: 202,000 and
190,000 inlined applications, 45 % and 72 % of them under argument nodes a
lowering before had bound.

## Measured before it was built

A flat profile of the preparation of `Syscall.ends` (`perf`, the model
symbols): the hash-consing 30 % (`Shared::hash`, `one`, `share_below`,
`insert`, `facts`), `Kera::children` 8 %, `Lowerer::lookup` 8 %,
`Canonical` 8 %, allocation 8 %. Counters: of 164,000 applications, 117,000
are formulas and 43 million of the 50 million frame steps; the values are
7 %.

## What landed

- **An instance context is kept by its content** (`Lowerer::context`): two
  uses of an instance whose substitutions come to the same lowered nodes enter
  one context. What is kept under a context is kept for every use of that
  content – the nullary members' lowered forms, and the key a recursive
  operator's body is lowered under (`rec_key`), which was a key per *use*
  and made a body lower once per use.
- **An application is keyed by its values** (`Lowerer::app_key`): the body,
  the contexts in force by identity, and each name of the scopes in force
  bound to a lowered value, with the node it is bound to. An application
  whose key was met is taken as that one came to. A hash of a name is a
  hash: a hit is confirmed by the names.
- **A taken application is a node of its own**: its root is made again over
  the same children, carrying the mark the root had before the application's
  own, so that the explicit-state engine names a step by the application
  that took it, as before.
- Not keyed: a context substituting an operator, a name in scope bound to an
  operator, an argument bound as a `LET` (its binder names are the first
  application's), and a body whose lowering has not been seen to take more
  than 8 frames. The first application of a body is lowered before its cost
  is known; the second is keyed and kept; the third is taken.
- The frames a taken application's lowering took are charged to the budget.

Spec: `spec/system/tla.md` §3 items 12 and 13.

## The first version cost a third more

Keeping values alone, with every key hashing each name of the context's
substitutions and copying the names, cost `Product` 8 G instructions
(`Product.cfg`, 1 state: 23.1 → 32.2 G) and gained `Syscall` 16 %: the
values are 7 % of the work, and a context substitutes every declared name of
its module – thirty entries a key, each a `String`. What made it pay: the
contexts shared, so that a key is its contexts by identity and the few names
of the application's own scope; formulas kept, which are the 86 %; and the
key built only for a body seen to take more than a few frames.

## The numbers

Release builds, one run each, one thread; `perf stat` over the process on
the P-cores; the outputs the same without their timings.

| | before | after | |
|---|---:|---:|---|
| `Syscall.ends`, 1 state (the preparation) | 21.5 G, 163 MB | **9.7 G**, 116 MB | −55 % |
| the same, 20,000 states | 78.5 G | **67.0 G** | −15 % |
| the same, whole: 41,323 states, 16 properties proved, 1 thread | 159.5 G, 163 MB | **147.8 G**, 124 MB | −7 % |
| the same, 8 threads | 167.0 G, 234 MB | **154.3 G**, 177 MB | −8 % |
| `Product.cfg`, 1 state | 22.5 G, 113 MB | **12.4 G**, 76 MB | −45 % |
| the same, 20,000 states | 42.4 G | **32.3 G** | −24 % |
| `Product.custody`, 1 state | 25.5 G | **14.8 G** | −42 % |
| the same, its whole 5,600 states | 54.5 G | **43.7 G** | −20 % |
| `AppMergeQueue.cfg`, 1 state | 36.1 G, 285 MB | **15.7 G**, 125 MB | −56 % |
| the same, 20,000 states | 75.0 G | **54.5 G** | −27 % |
| `Kernel`, whole: 1,297,622 states, 8 threads | 1,113 G | 1,116 G | 0 |
| `Sleeps`, whole: 40,745 states | 16.7 G | 16.7 G | 0 |

Over the whole corpus, 734 configurations at 2,000 states on one thread,
on `main` at `22ec8646`: **4,181 G → 2,748 G, −34.3 %**; the 148 that take
over 10 G, 3,452 G → 2,023 G (−41 %); median 0.998, a tenth of the cells
under 0.53, nine in ten under 1.00. On eight threads (on `d0d17ecb`),
4,320 G → 2,892 G (−33 %). Every exit code the same on both, and the outputs
of the 148 heavy cells identical without their timings.

One small cell loses: `Terminals.again` (2.30 G → 2.40 G), all of it in its
search – its preparation is the same 0.63 G either way, its outputs and its
counts the same. The term it searches is another's by node identity, and
whether a check or an action is looked up is judged by trials of its cost
(`reads::Gauge`): a trial that turns the other way is a search that keeps
less. The cells that gain do so by hundreds; this one loses a tenth of a G.

## Against TLC and Apalache

Whole runs, the same configuration, `perf stat` over the process (TLC's JVM
and Apalache's, JIT and GC threads with the rest); RSS is the peak resident
set. The machine was shared (a load of 40 to 50 on 20 cores), so wall times
are indicative only; the instruction counts are exact.

| cell | TLC 2.19 | nixie-tla 0.4.9 + this | nixie / TLC | Apalache 0.63.0 |
|---|---|---|---|---|
| `Syscall.ends`: 41,323 states, 38 invariants, 16 properties; 1 worker | 2,654 G, 8,353 MB, 187 s | **147.8 G, 124 MB**, 20 s | **0.056** | refused: a variable without a type annotation |
| the same, 8 workers | 2,799 G, 8,469 MB, 48 s | **154.3 G, 177 MB**, 9 s | **0.055** | |
| `Sleeps`: 40,745 states; TLC 8 workers | 114 G, 1,905 MB | **16.7 G**, 51 MB, 1 thread | **0.15** | refused: `Spec` not in the canonical form |
| `Tokens`: 1,195 states; TLC 1 worker | 6.3 G, 203 MB | **0.27 G**, 31 MB | **0.043** | 197 G, 368 MB: a bounded check of 10 steps, not the exhaustive one |
| `Kernel`: 1,297,622 states | refused: temporal formulas with actions | **1,116 G**, 1,033 MB, 8 threads, 75 s | | refused: `Spec` not in the canonical form |

Distinct states and states generated agree with TLC's on every cell. Apalache
reads only models written for it (`<Model>Inductive.tla`, with type
annotations); its check is bounded, and what it proves is another question.

## What was tried and is not there

- **The `LET`-bound arguments keyed with the rest**: a taken application's
  body binds the first application's binder names, so the `LET`s made for
  the second would not bind them. They are lowered as before.
- **A body keyed only once seen to take 24 frames**: the heavy cells lost
  more (AppMergeQueue +8 %) than the small one gained.
- **A body whose four keyed applications in a row were not taken, never
  keyed again**: a body applied to many sets of values before any repeats
  (`Effect(k', t, r)` over the tasks and the probes) was given up before its
  repeats came; `Syscall` lost most of its gain.

## What is left

- **The search**: `Kernel` is 1.1 T instructions, 0.8 T in the explicit
  search (8 workers, 16 s) and 0.3 T in the liveness searches of its
  properties, on one thread (`Renewed`: 513,525 SCC runs, 30 s; half the
  run's wall). On `Syscall.ends`, 57 G of the 20,000-state search is 20 G
  of step checks (17 properties × 920,145 steps), 8 G of invariants and
  29 G of generation and admission; its profile is flat (no symbol over
  5 %).
- **The hash-consing's per-node work**: `Shared::hash` 6 %, `Kera::children`
  9 %, `Arc::drop_slow` 4 % of what is left of `Syscall`'s preparation. The
  scope frames are `HashMap<String, Binding>` built per application (2 %),
  `body_reads` keeps a set of `String`s per body, and `instance_substitutions`
  resolves every declared name of the module at every use of a member.
- **The `LET`-bound arguments** are not keyed; so is a context substituting
  an operator.
- `just fmt` on `main` rewrites ten files no step of this one owns (comment
  banners, em dashes in five studies): a `chore:` of its own.

## How it was checked

The 148 heavy cells of the corpus, outputs identical before and after; the
exit codes of all 734. `nixie-tla-check`'s 697 tests (the TLC outputs, the
dumps with their action labels, the coverage, the reduction, every thread
count against the one-threaded search) and `nixie-tla`'s 238, two new: an
action applied again under the same values is a node of its own with its
mark and says what its argument says; an application under other values is
lowered again; a member applied again under one substitution is that
application, and under another is another. Clippy, rustfmt, rustdoc, the
gates that read sources.
