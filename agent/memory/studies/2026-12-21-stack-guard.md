# The stack budget's check: once per level, where the recursion is

**Date:** 2026-12-21
**Branch:** `perf/stack-guard`, on `main` after #281
**Engine:** `--engine=explicit` (`nixie-tla`'s evaluator, every engine's)

## The question

#275 closed #270: every recursion checks the thread's stack budget, and
the recursion audit refuses a function on a cycle that neither checks it
nor is covered by a check. It put `stack_guard!` as the first statement
of each. On the record-heavy family's cell of 58,056 states the explicit
search went from 541 G instructions to 700 G on one thread and from 656 G
to 841 G on eight – **29 %** – between two measurements of the same code
with one merge in between. The budget had to be kept; the question was
what in it cost a third of the interpreter.

## What was found

The same build with `StackBudget::can_recurse` made to return `true`
reads 558 G: the checks are the whole difference. Where they are: the
interpreter's step is `go_inner`, which reads its operands through
`go`, `boolean`, `integer`, `set_of`, `apply_ref`, `memo`, `path` and
`force_let` – all on the interpreter's cycle, all given a check. A level
of evaluation passes through four or five of them, and each check takes
the address of a local and reads four thread-locals (the anchor, twice;
the high-water mark; the limit). One check per level is what the budget
needs; the interpreter paid for five.

## What landed

- **The helpers' checks are gone.** Every path by which they recurse
  passes through `go_inner`, which checks: the audit's own rule for a
  member of a cycle ("every path back to it passes a check") covers
  them, and their lines in the ledger say whose check.
- **`go_inner` checks every eighth level.** `go` is its one caller and
  counts the level in `self.depth`; between two checks the evaluator
  adds at most eight `go`/`go_inner` frame pairs – a few kilobytes –
  against the budget's reserve of 128 KiB, so a stack past the budget's
  mark is refused at the next check with room to unwind. The step is the
  hottest statement of the search.
- **`value_in_set` checks where it recurses.** It calls itself down the
  set's own term for seven kinds of node (a set operation, a function
  set, a powerset, a record set, a product, an opaque symbol's argument,
  a filter); every other kind falls through to `set_of`, whose
  evaluation `go_inner` checks. A set the lowering folded to a value is
  asked of thousands of values a step and read by a search of its
  members: no recursion there, and no check now. (Measured: a fifth of a
  percent; kept because it is the same principle, made true in the
  function.)

The ledger's lines follow: the helpers are `budget: guarded by
\`go_inner\`'s check`, `go_inner` says every eighth level,
`value_in_set` says where.

## The numbers

Instructions, `perf stat` over the process, no LTO.

| | `main` | after |
|---|---:|---:|
| the cell of 58,056 states, one thread | 700 G | **575 G** |
| the cell of 58,056 states, eight threads | 841 G | **696 G** |
| the cell of 1,259 states, eight threads | 58.8 G | 50 G |
| the corpus, 624 cells, one thread | 3393 G | **3030 G** |
| the corpus, 624 cells, eight threads | 3739 G | **3340 G** |

The corpus at 2,000 states a cell: outputs identical before and after on
one thread and on eight, and one against eight; its eight threads cost
1.10 times one before and after (the copy per thread had taken that from
1.30). For scale, #275 and #276 had taken the corpus from 2916 G to
3393 G on one thread between two handoffs.

In steps: the seven helpers' checks were 96 G, `go_inner`'s at every
level 32 G more. What remains above the guardless build is 17 G: the
eighth-level check, and the check's own cost where it stays.

## What is left

- **A cheaper check.** `can_recurse` reads the anchor twice and the
  high-water mark and the limit besides: four thread-local reads, where
  one cell holding the anchor and the floor address would be two
  compares. The cell has two backends (`std` and `no_std`), so the change
  is in `nixie-base` and both; some 10 G on this cell.
- **Other engines and crates** had the same guards added (#275 touched
  19 crates); none was measured here. The rule that would find the same
  waste: a recursion whose every level passes a function that checks
  needs no check of its own.

## Correctness

The budget's own tests (`nixie-base`), the TLA crates' 1,064, the
recursion audit (every function on a cycle checks or is covered; the
ledger's lines say which), the corpus at one and eight threads before
and after: 624 cells, none differs. The gates through the shared build
slots (#281). A refusal still unwinds through a stand-in, at the next
eighth level at the latest.

## What this study does not show

The cost of the guards outside the explicit search (the SMT solver's
walkers, the parser); the cache behaviour of the check; wall-clock.
