# The stack budget: what a recursion costs, what overflows, and what the budget costs

> **Study** – dated 2026-12-21; issue #270 (and #255's remainder).  `main`
> at `6818f928` is the base: the recursion audit had found 575 functions on
> 191 cycles and none checking a stack budget; the ledger excused 133 by a
> cap and 40 by the parser's.  Decision: `nixie_base::stack`, and
> `spec/system/verification.md` §2.8.

## Question

Which recursion actually overflows a stack, at what depth; what does a
guard cost the hot paths; and is the parser's nesting cap an excuse for a
term walker, as the first ledger said it was.

## Method

- **The audit's resolver, made exact.**  Five defects let it draw edges that
  were not there and miss ones that were: a one-segment header matched any
  call ending in its name; a call spelled with a type (`m::T::f`) matched a
  bare function of the method's name; a call spelled with the impl block
  (`m::<impl T>::f`) was read as a module path; another crate's type of the
  same name as a local one (`nixie_sat::Solver`) resolved to the local one;
  and a closure's header, which names the closure it returns, was filed
  under both locations.  With calls resolved exactly, and every form of a
  budget check kept, the tree is 191 cycles holding 492 functions – not 575.
- **Floors, measured on the binary.**  The deepest inputs the SMT-LIB parser
  admits (60,000 levels), on the CLI with `NIXIE_STACK_MB=1`, and a 5,000-level
  bit-vector adder chain on 1, 2, 4 and 8 MiB: the binary of `main` against
  the one with the budget.
- **The same on wasm.**  `nixie-wasm` built for `wasm32-unknown-unknown`,
  the glue by `wasm-bindgen-cli` 0.2.130, run in node 26 (V8), with the
  budget's high-water mark exported for the measurement.  One process per
  run after a trap: a wasm trap unwinds to JS through the Rust frames and
  leaves the stack pointer where it was.
- **Cost.**  The perf gate and paired instructions against `main`'s binary.

## Numbers

**What the audit sees, after.**  19 crates, 32,194 functions, 191 cycles
holding 492 recursive functions: 377 check the budget as their first
statement, 84 are covered by a check on every path back to them (closures by
the function that creates them), 2 are held by a depth cap that was read
(`MINIMIZE_DEPTH_LIMIT` = 100; the cube generator's), 15 are a logarithm or
a small constant (balanced Tseitin trees, a halving core minimiser, the
kernel `scan`, entered once), 14 are not recursions (constructors, a `const
fn`).  None is unchecked.  381 `stack_guard!`s stand in the tree.

**What a stack costs, natively (release).**  The walkers over a goal's
Boolean structure spend about 50 KiB on any goal at any depth – a flat 50
KiB at 300 and at 3,000 levels, for `not`, `ite`, `and`, `bvadd`, `+`; the
explicit-stack conversions hold.  The ring-polynomial rewrite of a
bit-vector adder chain is the exception: about 200 bytes a level, and

| stack | `main`'s binary | with the budget (default 1 MiB) |
|---|---|---|
| 1 MiB | **abort** – "overflowed its stack" | 5,000 levels: `unknown`, `stack budget exhausted` |
| 2 MiB | **abort** | – |
| 4 MiB | `sat` | `sat` (deepest guarded walk 63 KiB on other shapes) |

**On wasm** (node 26, the module's 1 MiB stack): the same chain costs 290
bytes a level; the anchor sits within a few KiB of the stack's top; a walk
is trapped ("memory access out of bounds") past about 1,005 KiB: 3,400
levels answer, 3,700 trap.  With the budget: at 1 MiB, 3,000 levels `sat`
(853 KiB) and 5,000 and 60,000 levels `unknown`, refused at 896 KiB; the
default on `wasm32` is 768 KiB, a third of the stack kept above the refusal.
A `concat` chain is 16 KiB deep on wasm and 63 natively at 5,000 levels: its
earlier "trap" was an instance already broken by the adder chain's.

**Before the budget could run on wasm at all:** `new WasmSolver()` panicked
– `std::env` "not supported on this platform": `nixie-base` gated its
environment snapshot on `std`, and `wasm32-unknown-unknown` has `std` and no
environment.  The target was only ever `cargo check`ed.  The snapshot is
now gated on having an environment; the README's example runs.

**The default follows the build's frames.**  1 MiB optimized; 4 MiB under
`debug_assertions`, where the context simplifier walks its full 512 levels on
a goal of four assertions (a finite-bag model with a symbolic multiplicity)
at 917 KiB of debug stack – a release-tuned default refused a walk debug
builds have always made inside an 8 MiB test stack, and one test in 10,814
said so; 768 KiB on `wasm32`.

**Main moved under the work** (#272, #273, both TLA): 191 cycles holding 492
functions before and after; the two added none.

**Cost.**  Against `main` at `189a6e38`, both binaries built from their
own trees into target directories of their own: paired instructions 1.0000
over the twelve cells (the counts differ by parts in ten thousand either
way, the conflicts identical in every cell); the perf gate conflicts 1.000,
decisions 1.000, wall 1.01, no verdict mismatch.  The guards cost nothing
measurable.

One number is recorded because it misled first: against `bin-on`, the binary
the earlier studies of this series paired with, the candidate measured 0.881
– twelve percent *fewer* instructions – with either `UnionFind::find` (an
A/B), and `main` measures the same against it.  That baseline is not
`main`, and a ratio against it says nothing about a change.  And two source
trees that share package names and versions in one target directory collide:
`cargo` calls each fresh and the one binary path holds whichever built last.
The binaries were verified distinct by content before being measured.

## Verdict

- The parser's cap bounds work, not stack, and was no excuse: a 5,000-level
  chain is within 2^16 and overflowed a 2 MiB stack.  Every recursion on a
  cycle now checks the budget, a cap included; the two that do not are held
  by caps of 100 and of the cube generator's depth, read.
- The stand-in claims less – never a conflict, a model or a verdict – and
  the operation's top level answers `unknown` and stays there until `reset`.
  A PlusCal algorithm's statements recurse with their nesting: 1,000 nested
  conditionals are the translator's own budget error at 96 KiB of room and
  translate with the budget lifted.
- A wasm trap leaves the instance unusable: the budget is what keeps the
  module alive on a deep input, and its wasm default leaves room for the
  frames between guards.

## Not this study's

- The PlusCal translator's time on nested statements: 1,500 nested
  conditionals take 17–31 s with the budget lifted, super-linear in the
  nesting.  It is a cost, not a soundness matter, and it is not measured
  here.
- Calls through `dyn` objects and function pointers (49,340 sites) are
  outside the audit's graph.  None was found recursing with its input in the
  paths measured; the count is printed so the blind spot stays a number.
