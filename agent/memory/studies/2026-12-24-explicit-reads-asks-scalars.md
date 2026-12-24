# The reads' asks in line, and a scalar's number by its identity

**Date:** 2026-12-24
**Branch:** `perf/tla-reads-next`, on `main` at `87abbd7d` (0.4.9, #330
merged)
**Engine:** `--engine=explicit`

## The question

After #330 a count by instructions retired (PEBS: `perf record -e
instructions:uP`) of `Syscall.ends` whole is still spread thin: `apply_ref`
8 %, `Value::eq` 6 %, the checks' walks (`holds_kept`) 5 %, `Value::hash`
5 %, `go_inner` 5 %, `Read::answer` 4 %, the steps' walks 3 %. One
instruction of `holds_kept` took 5.7 % of the samples: the return of
`Hashes::ask`.

## What was found

- **158,100,072 asks** of the answers' table in one run (131 M hits, 27 M
  misses, 7.9 M of them answered by a slot), 160 a step for 17 checks.
  Each test of a walk was two calls out of line (`ask`, then `Trees::at`)
  and a 48-byte struct written by the callee, copied by the caller to
  another place on the stack, and read back: about 65 instructions for a
  hit.
- **19,028,878 comparisons as values** (`Trees::alike`), all equal, none
  with no answer: a scalar answer has no address to be held by, so it had
  no slot, and the first test on it in a step read the state again
  (`Read::answer`) and compared, to learn a number the next test used.
  Seven in ten misses were such a scalar.
- **The evaluations**: `Next`'s walks 51.8 M terms, the checks' misses
  31,329 evaluations and 34.3 M terms; `assumed` and `fairness_on`
  together 0.8 G. The evaluator is two fifths of the run at about 580
  instructions a term, and is not this step's.

A profile by instructions without PEBS (`-e instructions -c N`) lands on
the instruction after a stall: an `Arc` count and a locked load looked hot
in it, and are not. `instructions:uP` is exact, and every number here is
from it.

## What landed

- **The hit in line** (`nixie-tla/src/reads.rs`): `Hashes::ask` answers
  from the table in line and goes to `miss` out of line; `Trees::is` and
  `at` compare the hash and the number in line and go to `alike` and
  `aside` out of line. What an ask returns is a `Learned` (a hash and a
  number, in registers) and the slot's place; `Asked` is three references,
  copied by hand where a value is compared. Kernel whole −3.1 %,
  `Syscall.ends` −8.3 %.
- **A scalar's number by its identity**: a scalar answer has a slot of its
  own (4,096, apart from the address slots, 2,048 now from 512), keyed by
  its `Ident` and compared as what it is, never by its hash alone. Its
  number is learned once it is compared, and found in every state after.
  `Syscall.ends` −8.6 % on top, `Sleeps` −3.8 %.

Spec: `spec/system/tla.md` §4 item 21.

## The numbers

Release builds, `perf stat` over the process on the P-cores, one run each;
the outputs the same without their timings. `main` is #330's.

| | `main` | this | |
|---|---:|---:|---|
| `Syscall.ends`, whole: 41,323 states, 920,145 steps | 137.9 G, 122 MB | **115.4 G** | −16.3 % |
| `Kernel`, whole: 1,297,622 states, 8 threads | 920 G, 1,068 MB | **851 G**, 1,040 MB | −7.5 % |
| `Sleeps`, whole | 16.07 G | **14.92 G** | −7.2 % |
| `Product.custody`, whole | 39.6 G | **37.6 G** | −5.1 % |
| `Tokens`, whole | 0.268 G | 0.261 G | −2.7 % |

The corpus, 748 configurations at 2,000 states on one thread: **2,686 G →
2,576 G, −4.1 %**; median 0.980, a tenth of the cells under 0.921
(`SyscallAsEntries` −27 %); no cell worse, every exit code the same.

Against TLC 2.19 on `Syscall.ends`, whole, one worker each: 2,654 G and
8,353 MB against **115 G and 122 MB**.

## What was tried and is not there

- **The fields of an overlay as an iterator** over the base with a search
  of each overlay's changes per field, for the gathered row and its
  allocation: +6 % on `Syscall.ends`. A search per field is dearer than the
  row.
- **`Name::cmp` in line** everywhere: +0.3 %.
- **A function's string or integer key searched without a value made**:
  no difference.
- **The scalar of the last miss held for the test that follows**: −3.8 %
  on `Syscall.ends`, +0.5 % on `Sleeps`, the store spent where few scalars
  are compared. The table is the better shape.
- **The scalars in the address slots**: 7 % worse on `Syscall.ends`, the
  scalars turning the shared values' hashes over. Their own table.

## What is left

- **The evaluator**: two fifths of a search, 86 M terms on
  `Syscall.ends`, ~580 instructions a term, in `Result<Value>` moved by
  hand, environments hashed by name, and a navigation (`apply_ref`,
  `Value::eq`, `Value::hash`, `Fields::iter`, `Name::cmp`) that is a
  quarter of the run.
- **Fewer asks**: 131 M hits a run are the walks' tests; one walk for all
  the checks of a step together would ask each read once.
- **The misses**: 27 M a run, 30 a step, each a navigation of its path.

## How it was checked

The 161 cells of the corpus over 5 G, outputs identical before and after;
all 748 exit codes the same. The three TLA crates' tests (1,009), one new:
a scalar answer is numbered once and found by its number in another state,
and another answer is not found. Clippy, rustfmt, rustdoc, the gates that
read sources.
