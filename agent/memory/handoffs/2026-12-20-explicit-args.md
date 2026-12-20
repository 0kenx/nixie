# Handoff – an argument is read once, and `@` reads the accumulator by name

> **Handoff** – 2026-12-20, the session after [the comparison with
> TLC](2026-12-20-explicit-perf.md): `perf/tla-explicit-bindings` on `main`
> after #268 (its merge), two commits: the change and the study. Read with
> [the study](../studies/2026-12-20-explicit-args.md), which has the
> numbers, the rules as they were narrowed, and what was left.

## Read first

- The study: what was measured, what landed, what was tried and left.
- The contract: `spec/system/tla.md` §3.11 (an operator's argument bound
  as a `LET`, `@` by name, a `LET` evaluated as a value kept whatever it
  reads); `lower.rs`'s module doc (`# Inlining`) and
  `Lowerer::with_let_bindings`.

## What landed

One commit (`perf(tla), perf(tla-check), test(tla), test(tla-check), spec`),
on the explicit engine's lowering only (`Lowerer::with_let_bindings`; the
encoder's terms are as they were):

1. `Frame::WrapLets`: an operator's argument the body reads, whose
   evaluation allocates, branches or iterates (`lower::is_a_read`), and
   that is a value or mentions no `'` (`lower::is_a_value`), is bound as
   a `LET` the body forces on its first read. A read, an unused argument
   and a formula that mentions `'` (an action) are spliced in as before.
2. `Frame::BuildExceptLets` and `build_except_lets`: an `EXCEPT` whose
   updates read `@` is built with its accumulators bound, `@` reading
   the one before its update by name (`Frame::BindExceptAt::acc`).
3. `eval.rs`: the `Let` arm keeps a binding's value whatever it reads
   (its scope is one evaluation; the successor enumeration's own bindings
   keep `bind_lazy`'s rule), and `path()` forces a binding only when it
   will be kept.
4. Tests: `nixie-tla/tests/lower.rs` (the lowered shape, with and without
   the bindings), `nixie-tla/tests/eval.rs` (TLC's value of `@` through
   the bound accumulators), `nixie-tla-check/tests/threads.rs` (`BOUND`,
   9 states; `WRAPPED`, 27 states – TLC 2.19 pins, every thread count).

## The gate

- `cargo nextest run -p nixie-tla -p nixie-tla-check -p nixie-tla-syntax
  --all-features --lib --bins --tests` – 1,041 passed, 1 skipped; their
  doc tests; `RUSTDOCFLAGS='-D warnings' cargo doc --no-deps`; clippy with
  the workspace's flags; `cargo fmt`; the fourteen `just` gates – the
  twelve, and `debug-only-gate` and `recursion-gate`, which `main` gained
  under this branch (#269, #271): the new walkers carry their own stack,
  and the audit's lines for the evaluator and the lowerer follow the `impl`s
  their doc comments moved.
- Each rule's mutation fails exactly one test: a kept value outliving its
  binding, `@` reading the base, a step bound instead of walked.
- The corpus on the final tree: 621 cells, 620 outputs byte-identical, the
  one that differs timed out before (900 s; it completes now).
- Instructions, one core, 2,000 states: the record-heavy family
  4,635 G → 54 G, 1,630 G → 69 G, 433 G → 46 G; a chain through a primed
  argument 302 G → 9 G; over the corpus a median of 1.00, a tenth over
  1.03, the worst 1.23; the sum a quarter. The three heaviest cells of the
  family complete with TLC's distinct states.

## What is left

- **The mutants** (1,799 cells) were not run to the end on the final
  tree. Run them before the PR is merged, if the corpus's practice is to:
  a mutant that stops failing is the sharpest check it offers.
- **A memo inside a `LET`**: keyed by the `LET`'s name, bypassed until
  forced; the bindings put more memos in that position (the worst cell,
  a model of mutexes, 1.21 G → 1.48 G). Keying by what the definition
  reads was tried (`memo::facts`, substituting a `LET`'s bound name in
  its body's free names, impurity inherited): the worst cell to 1.33 G,
  but the record-heavy cell +6 % and four cells' reported "evaluations on
  fresh states, kept" moved through the invariant planner, which shares
  `facts` – unexplained, so dropped. The patch is in this session's
  scratch if it survives (`/tmp/nx/runs/memo-planner.patch`), else the study's paragraph.
- **Against TLC on a quiet machine**: the 25 cells were not rerun on this
  snapshot. The family's three cells: 122 s of CPU on one thread for the
  record-heavy one (TLC did not finish it in 1,500 s with one worker);
  its two larger cells 92 s and 129 s of wall at four threads under a load of
  37 (TLC at eight on a quiet machine: 34 s and 53 s).
- **Eight threads still cost 2.2 times one thread's CPU** on the
  record-heavy cell; the atomics are 12 % of the profile now (35 % at one
  thread, 64 % at eight, before). The rest is not yet attributed: the memo
  tables' lookups are 10 %, `go_inner` 28 %.
- Everything [the study before](../studies/2026-12-20-explicit-perf.md)
  left: the fairness guarded by a state predicate, the composition's
  cells, the memo tables' memory, `--workers` defaulting to one.

## How to measure

- Instruction counts decide: `perf stat -x, -e instructions:u -- nixie-tla
  check --engine=explicit --workers=1 --max-states=2000 --config=C
  Model.tla`, both builds without LTO in target directories of their own.
  A 2,000-state cap bounds a cell to seconds; the heavy ones to minutes.
- By phase and by node, when a count must be attributed: a temporary
  counter in `Evaluator::go_inner` keyed by node kind, a phase tag set at
  `search.rs::expand`'s joints, and a per-node count by `Rc::as_ptr` for
  the kinds in question. Remove after; never print a lowered `Next`.
- The corpus: `/tmp/nx/corpus_run.py` if it survives (cells from a
  snapshot, `NIXIE_TLA_LIB` for `EXTENDS`/`INSTANCE`, `perf stat` per
  cell, an output digest with the timing lines stripped). Without it, the
  study before says how.

## What the session left

- The branch `perf/tla-explicit-bindings`, two commits on `main`, pushed.
- The scratch `/tmp/nx` removed, except `runs/` (the corpus tables, the
  instrumentation patch, the runner) if the bench is to be resumed.
- The worktree clean.
