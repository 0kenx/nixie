# The explicit search: a journal is folded from where it was folded to

**Date:** 2026-12-24
**Branch:** `perf/tla-left-folds`, on `main` at `87abbd7d`
**Engine:** `--engine=explicit`

## The question

A model of a journalled component whose bounds were too wide held 24 GB on
twenty threads. Its bounds are the model's to mend, and were; but a state of
it cost 390,000 to 530,000 instructions, more the longer the search went on.

One invariant, "what the journal folds to is what is held", was more than the
whole search without a check: at 100,000 states 11.3 G with no invariant,
24.9 G with that one, and at most 14.1 G with any other. `Value::hash` was
24 % of the search. The invariant is written

```tla
Fold(s, j) == IF j = <<>> THEN s ELSE Fold(Do(s, Head(j)), Tail(j))
```

and was run as written: every tail built, each hashed whole to key the call's
kept value – quadratic in the journal – and all of it again for the next
state, whose journal is this one's and a record more.

## What landed

- **Left folds** (`nixie_tla::folds`): an operator of that shape is run as a
  loop from the longest prefix of the sequence whose outcome is kept, as a
  database maintains an aggregate over a log that is appended to. A prefix is
  found by the identities of its elements, which a state shares with its
  predecessor. 1,024 places per evaluator, whatever the size of the search:
  states met one after the other are siblings, and share all but the end.
- **`Len`, `Head`, `Tail`, `SubSeq`, `\o`** read the sequence they are given;
  each copied it first.

Spec: `spec/system/tla.md` §3 item 14.

## The numbers

Release code, one thread pinned to a P-core, `instructions:u`; outputs the
same but for their timings.

| | `main` | this | |
|---|---:|---:|---|
| the model, 150,000 states, safety | 59.0 G | **36.0 G** | −39 % |
| … 300,000 states | 127.8 G | **72.7 G** | −43 % |
| … 800,000 states | 417.8 G | **219.6 G** | −47 % |
| the model as mended, whole: 100,066 states, liveness too | 52.3 G | **32.2 G** | −38 % |

`main` is the branch of #330 as built before it was merged; on the `main`
before it the ratios were the same within a point.

The corpus, 804 configurations at 2,000 states: 2,722.9 G → 2,722.7 G, median
1.000, worst +0.7 %, best −15 %; every output and exit code the same. It has
few such operators and 2,000 states are short journals: this is a gain for
models that replay a log, and nothing for the rest.

The 34 configurations of the 12 models with a recursive operator and `Tail`,
at 40,000 states: outputs and exit codes the same; `BindingRequests` −31 %,
`Checkpoints` −15 % and −5 %, `Trees` −3 %, the rest between −2 % and +0.2 %.

## What it does not do

- **Memory.** 760 bytes a state is the states, each with a journal of its own.
- **Other shapes**: a right fold (`Head(q) + F(Tail(q))`), one whose step
  reads the rest of the sequence, one that reads a state variable, one under a
  `LET`, and `ApaFoldSeqLeft`, which has its own node.

## What is left

The profile of the model is flat: value hashing 9 %, the checks judged by
parts 8 %, the actions' walks 5 %.
