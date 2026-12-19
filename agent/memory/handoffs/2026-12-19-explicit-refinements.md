> **Handoff** – 2026-12-19, the session behind the follow-up to #237,
> from `perf/tla-explicit-next` (a branch off `870a44a7`, the merge of
> #237). Issues #239–#244; designs it closes into: #229, #230, #231, #232;
> tracking #234.

## Read first

- The study: `agent/memory/studies/2026-12-19-explicit-engine-after-reduction.md`.
- `spec/system/tla.md` §4.15 (the footprints, the self-loops, the limit) and
  §4.17 (the gated `--induct`).
- The fast branch (`2eb81dba`, interned names and shared values) is under
  all of this; the work was merged onto it and measured again.
- `threads` (#242) is unblocked in principle: `Value` is `Rc`-based, so a
  search that crosses threads still cannot share one; the design in #242
  stands.

## What landed

- **#239** Finer footprints (`explicit/actions.rs`): a read of a successor
  cell is that cell when the action assigns the variable; a membership of an
  unknown element in direct positive position is a monotone read; an
  assignment determines the successor only where the action asserts it.
  Ten pins in the module.
- **#240** A self-loop leaves the ample set (`explicit.rs`,
  `successors`), when the actions that stay are independent of it; and a
  run whose replay undid every ample set says so. Four pins in
  `tests/reduce.rs`.
- **#241** `--induct` (`Bmc::induction_step_of` in `bmc.rs`,
  `explicit::inductive`, `explicit::check_inductively` and the gate in
  `check_inner`, the flag in the binary). Asked once the search has
  `INDUCT_GATE` states; the base case by evaluation; 4,000 conflicts and
  five seconds a query. Opt-in: on top of the fast branch it costs two to
  four seconds on the two public cells long enough to ask and gains none.
  Eleven pins in `tests/induct.rs`.
- **The frame analysis deduplicates by the term** (`frames.rs`; `Kera`
  derives `Eq` and `Hash`): the preparation of a frame-heavy specification
  three to eight times faster.
- **#242** threads: design and what blocks it. **#243** sleep sets: why
  not. **#244** symmetry: scope, design, oracle.

## The gate

The lightweight gate of #237's handoff, on the tree that was merged, once
the PR is: build, clippy (the workspace flags), rustfmt, rustdoc, the
eleven script gates, each TLA member alone, the tests of the three TLA
crates and their doc tests. Not `just verify` and `just test` over the
workspace.

## What is left

- The follow-up of #239: cross a data-choice binder only where its value
  reaches a written cell; `bcastFolklore` N = 4 has 320 actions today.
- The frame analysis' coarse pass runs before type inference, in rounds
  capped at `4 · variables + 16`: a specification inference will decline
  pays all of them (`smr`: 23 s to be declined). A worklist over the
  assignments a changed universe can affect is the fix.
- #242 after `feat/tla-explicit-fast` lands; #244 whenever a large item is
  wanted next.
- #229's remaining acceptance: the matched-null arm, the visible-action
  rule for action invariants, the audit over the private corpus.
- #230's tail, open until a corpus pair is named.
- None of this was measured on the private corpus of #227.

## How to run it

```
nixie-tla check --engine=explicit --reduce[=audit] [--induct] --config=M.cfg M.tla
```

`--reduce` prints why it did not apply when it did not; the gate prints when
it asked and what the solver proved. `NIXIE_TLA_DUMP_QUERY=<dir>` writes the
step as `ind_k1.smt2`.

## What the session left

- Nothing: the worktree `/media/data/proj/nixie-explore` and its branch
  were removed when the PR landed. The bench harness, the cells and the
  logs are under `/tmp/nixie-por-investigation/` and go with the machine.
