# Handoff – issue #129: the items half, five crates in; the rule (one compile, two verdicts), the tools, and where each crate stands

**Handoff** – 2026-12-12, on `refactor/129-pub-items` at the commit that follows `c0db304d`, rebased
onto `efaff658`. Issue #129 is the dead-`pub` sweep: bucket A (uncalled
modules) and bucket B (intra-crate-only modules) landed on `main` in early
December; what it left open is "the items half" – the `pub` items no other
crate names. This page says what five crates did under one rule, what the
rule cannot decide, what the first commits did beyond it, and what the next
session needs for the other five.

## What landed

| commit | what |
|---|---|
| `d3428203` | the ratchet's three defects: `pub(crate)` items were counted as public (1 288 of 4 944), the four `bench/*` members were never read as consumers (8 items), and `just audit-pub` could not fail (no `-e`; the count had gone 5 012 → 5 054 over its ceiling). Ceiling re-recorded at 3 548 / 13 |
| `2fb0953b` | `nixie-math`: 212 narrowed, 117 dead deleted, 7 modules deleted with 89 tests, 66 behind `cfg(test)`; 3 548 → 3 362 |
| `41c239ec` | `nixie-base`, `nixie-nlsat`, `nixie-opt`: 187 narrowed, 51 dead deleted, 76 behind `cfg(test)`; 3 362 → 3 215 |
| `3c21e72f` | `nixie-core`: 447 narrowed, 18 modules deleted with 151 tests, 361 behind `cfg(test)`; 3 215 → 2 811 |
| `652dcf2a` | three gates could not fail (`dead-state-gate`, `doc-gate`, `member-check` ran a check, then an `echo`) |
| `ead6a6f6` | `just audit-pub` joins `just verify` and `just lint`; the spec's "the three gates" says the gates |
| `c0db304d` | the tactic combinators the specification names are back (`OrElseTactic`, `RepeatTactic`, `ThenTactic`) |
| the commit that follows `c0db304d` | this page and the tools as they stand |

In total: 846 items narrowed, 25 modules deleted with their 240 tests, about
19 500 lines gone; the report 3 548 → 2 811 items.

Gate at the tip: `just verify` green – build, clippy `-D warnings`,
check, rustfmt, rustdoc, every gate (`audit-pub` among them now), `no_std`
with warnings denied, both wasm32 builds, the 26 members alone. `just
test`: 11 157 run, 11 155 pass (6 slow), 22 skipped, and two time out at
180 s – `nixie-solver::integration::bv_odd_width_blast_differential::odd_width_identity_pairs_hold`
and `nixie-theories::bv::solver::order::tests::order_network_random_differential`
– each alone as well, under a load of 40–50, in two crates whose sources
are `main`'s; the timeouts the #135 and #138 records name on the pristine
tree. `just test-doc` fails on one doctest of `nixie-tla` (`slice.rs:19`,
"y is outside the cone of x"): it fails on `main` too, and no crate of this
sweep's touches it.

## The rule: one compile, two verdicts

1. **Narrow** every unrestricted `pub` item the corrected script reports for
   the crate, except what a guide's Rust snippet names and what the crate's
   own `tests/`, `benches/` and `examples/` name by text (those are other
   crates: they cannot see `pub(crate)`).
2. **The compiler keeps what must stay public**: a type in the signature of
   a public method (`BranchCutSolver::new(BranchCutConfig)`), a type the
   crate's own tests name only by inference (`FieldCtxError`, returned
   through `FieldCtx` – the name scan cannot see that), a `bench/*` member's
   use. Their root re-exports stay with them, attributes and all.
3. **`dead_code` gives two verdicts in one compile.** `cargo check
   --all-targets` builds the crate as its plain unit and again as the
   unit-test harness, and each reports for itself. Nothing is compiled a
   second time: the harness unit is the same unit under
   `--lib --profile test`, so that invocation, right after a green
   all-targets compile, is a cache read (a fraction of a second, no rustc);
   the plain unit is *not* the same unit under `--lib` alone (it would be
   rebuilt after every edit), so it is never asked for – its verdict is in
   the compile's own count.
   * dead in **both** units (the diagnostic comes twice) → deleted, with the
     `impl` blocks it empties and the orphans it leaves (a trait member the
     trait no longer declares);
   * dead in the **plain unit alone** (once, and not in the harness log) →
     reached by the tests only → `#[cfg(test)]`, as `8d1e25a3`'s helpers;
     so are the imports only it uses. Its tests stay.
   * dead in the **harness alone** (in the harness log, once) → live in the
     plain unit: a public item that nothing in the crate reaches, or
     non-test code's. *Never the loop's to delete*: it is left and listed in
     `unreached-list.json`. These are the issue's pruning candidates – public
     API nothing reaches – and a decision per crate, not a verdict.

   Why two verdicts: the first attempt used the plain unit's alone and
   deleted, in `nixie-math`, 194 of 673 unit tests – among them twelve tests
   of the live finite-field Gröbner engine, whose helper
   `reduces_to_nonzero_constant` only they call. A helper of live code and a
   dead function look the same to `dead_code` without the tests compiled.
4. **Fields and variants are by hand**: never read or never constructed in
   both units, they go with their initialisers and match arms
   (`PropagationResult::TheoryConflict` in `nixie-nlsat` had three sites).
5. **A module whose every production item is dead in both units, or behind
   `cfg(test)`, is reached by nothing in production** (short-named exported
   orphans are invisible to both the name scan and `dead_code`): deleted
   with its tests under ADR 0023 #1, unless the specification names it
   (below).
6. **Documentation follows the tree**: rustdoc's `-D warnings` names a public
   doc that links to a now-private item; crate docs and the spec's module
   tables lose what the tree lost (`foundations.md` §2.1: `bdd`,
   `simplex_solver`, the one checked form `rational` still exports).
7. **Then the configurations**, in this order: `no_std` (`-Dwarnings`) names
   the imports used under `std` only – they take `cfg(any(test, feature =
   "std"))`; the wasm32 builds and the default-feature build follow.

## What the first three crates' commits did beyond the rule

The sweep that produced `2fb0953b`, `41c239ec` and `3c21e72f` deleted on
the harness unit's verdict alone. In that build rustc does not count a
crate's exports as live, so "dead" there also condemns every public item
that nothing in the crate reaches. About 150 public items went that way
across the five crates – the tactic framework's probes and e-matching
heuristics, `CondTactic`/`WhenTactic`/`FailIfTactic`,
`IdentityConverter`/`ChainConverter`, `extended_ops`' bounds and sums, nlsat's
`cad` pieces – items the narrowing step had left public on purpose. They
are unreachable public items, which is what #129 exists to prune, and they
stay deleted; but they were never "dead even with the tests", and those
commit messages say so.

**The audit** (on `nixie-core`, the crate with the most of them): the 91
definitions its commit removed from files that survive have, as their only
non-test users, their own `impl` blocks (removed with them) and two fields
removed by hand. A deletion of that kind can only cascade through items that
are themselves unreachable; the workspace compiles; no integration test,
bench or example changed; every test passes. Nothing reachable went. The
root paths of every public item that survives are intact (one leaf per
crate was checked against `main`).

**The exception**: `spec/system/extension-points.md` §4 and
`term-language.md` §6 name `ThenTactic`, `OrElseTactic` and `RepeatTactic`
as the tactic extension API; two were deleted and the third narrowed behind
`cfg(test)`. `c0db304d` puts them back as on `main`, `combinators.rs` whole,
so `cancellation_requested` is public again as `TimeoutTactic`'s
documentation describes it.

## What the rule cannot decide: two places left as they are

* **`nixie-opt`'s six shipped solvers** (`rc2`, `maxhs`, `pmres`, `ihs`,
  `sortmax`, `cardinality_network`): reached by the tests only, and
  `optimization.md` §1.2 says "`nixie --maxsat` reaches none of them".
  Restored with their root re-exports. The product's RC2 is
  `maxsat/algorithms.rs` over `maxsat/oll.rs`.
* **`nixie-math`'s three spec-named clusters**: the F4 algorithm
  (`F4Algorithm`, `grobner_basis_f4`), `hilbert_basis` and `SparseMatrix`,
  named in `foundations.md` §2.1, reached by the unit tests only.

Each is the question #138 asked of the QE trio: wire up, or delete.

**`nixie-spacer` is neither**: when the first version of this page was
written, `model-checking.md` §4 said "No product binary exposes it
directly", and the rule would have gated the PDR engine itself (176 items in
a dry run; 150 more dead even with the tests). That reading is out of date:
#209 (`feat/207-horn-route`, open at the time of writing) wires the CLI's
`(set-logic HORN)` to Spacer. Once it lands the crate is reached from a
product and is a crate to sweep – 213 items. Re-read its page first: it
should say so by then.

## Where each crate stands

The counts are the script's per crate, items and the 13 modules together.

| crate | reported at `efaff658` | narrowed | stays public, by the compiler | deleted | `cfg(test)` | reported at the tip |
|---|---|---|---|---|---|---|
| `nixie-math` | 280 | 212 | 15 | 117 dead + 7 modules, 89 tests | 66 | 87 |
| `nixie-base` | 10 | 10 | 0 | 1 dead | 8 | 0 |
| `nixie-opt` | 75 | 62 | 7 (its bench) | 22 dead | 36 | 44 |
| `nixie-nlsat` | 125 | 115 | 10 (its bench) | 28 dead | 32 | 23 |
| `nixie-core` | 514 | 447 | 35 | ~390 definitions, 18 modules, 151 tests | 361 (+ 11 imports) | 111 |
| `nixie-spacer` | 236 | – | – | – | – | 238 (above) |
| `nixie-proof` | 329 | | | | | 330 |
| `nixie-sat` | 555 | | | | | 557 |
| `nixie-solver` | 392 | | | | | 392 |
| `nixie-theories` | 1 045 | | | | | 1 047 |

1 979 items are waiting in the four crates not started (277 in
`nixie-proof`, 491 in `nixie-sat`, 260 in `nixie-solver`, 951 in
`nixie-theories`), 213 in `nixie-spacer`. Counts move by one or two between
bases: an item can be "named" only by a file another commit changed – the
name scan's nature, and why the total, not a crate, is the ratchet.

Expect in each crate: a loop of 10–60 compiles (a big crate is 10–60 s a
compile under this machine's load), a field-and-variant pass, module
decisions against the spec's pages, a documentation pass, and – now that the
loop leaves them – a decision on the public items nothing reaches
(`unreached-list.json`). Expect too what `nixie-opt` and `nixie-spacer`
showed: the engine the product runs narrows cleanly; the capability a spec
page describes and no binary reaches does not.

## Findings about `main` on the way

* `just audit-pub` could not fail, and was in neither `just verify` nor
  `just lint`. Both fixed (`652dcf2a`, `ead6a6f6`); the ceiling is now a
  gate every later commit must keep.
* `just dead-state-gate`, `doc-gate` and `member-check` had the same shape
  (`set -uo pipefail`, a check, a closing `echo`): fixed in `652dcf2a`.
* At `c6499fe2` the `no_std` configuration was broken twice – `nixie-sat`
  calling three `#[cfg(feature = "std")]` methods of the relevancy arm
  (`decide.rs`, `search_ext.rs`) and `nixie-solver`'s `set_model.rs`
  passing `&&TermId` to `HashMap::get` – and `env-gate` failed on a stale
  registry. #208 fixed the first two; `efaff658` the registry, the
  `nixie-tla-check` rustdoc links and the fmt failures.
* The report's "own tests name it" class is large in `nixie-solver` (119
  items) and `nixie-theories` (90): integration tests are other crates, so
  those stay `pub` and counted, as the thirteen modules of bucket B do.
* A name can be "used" by a field: `nixie-proof`'s fingerprint test has a
  `structural_hash` field, and that kept `ast/utils/hash` out of the report
  until narrowing showed every item in it dead.
* In the harness unit a crate's exports are not live. That is the fact
  behind the previous section; any future "dead even with the tests" must
  read both units.

## How to continue

The tools are beside this page, `2026-12-11-issue-129-items-half.tools.sh`:
`sh` it into a scratch directory. They are session-local and hard-code the
scratch directory (`/tmp/nixie-129`); the worktree is an environment
variable, `NIXIE_SWEEP_WORKTREE` (default `/media/data/proj/nixie-wt-129`).

1. `python3 census.py <worktree>` writes `/tmp/nixie-129/census.json`; a
   plan is its rows of one crate whose `vis` is `pub` and whose class is
   `nobody` or `src-only` (not named by the crate's own `tests/`, `benches/`,
   `examples/`, not in a guide's Rust fence).
2. `NIXIE_SWEEP_WORKTREE=<w> run.sh <crate> <plan>` is the loop: one real
   edit per compile and one compile per iteration – re-exports narrowed,
   kept public, promoted, pruned; errors gated or deleted; dead deleted
   before anything is gated; `cfg(test)` last. It stops with `NO PROGRESS`
   when a compile's diagnostics repeat (every tool failure in the pilot was
   a stale offset: one edit, one compile), and at the fields-and-variants
   pass, which is by hand. `NIXIE_SWEEP_STOP_AT=dead` stops it at its first
   dead-code verdict, for a look; `NIXIE_SWEEP_TRACE=<regex>` (with
   `NIXIE_SWEEP_TRACE_FILE=<file>`) prints a file's matching lines each
   iteration.
3. `post.py test-only <crate>`, `post.py remainder <files>`: which modules
   the loop left with nothing in production, and what each still holds.
   Check each against the spec's pages before deleting (`drop-module`) or
   restoring (`git checkout <base> -- <file>`, and the root re-exports).
4. `verify.sh <crate>`: fmt, check, clippy, rustdoc, doctests, hollow scan;
   `docfix.py delink` for the public docs that link to a private item – and
   read each sentence afterwards: a de-linked name that was *deleted* leaves
   a sentence about something that no longer exists.
5. Then the configurations, in order: workspace all-features all-targets;
   `no_std` with warnings denied, and for every import it calls unused
   `python3 usefix.py gate-std <worktree> <log>` (they are used under `std`
   only); both wasm32 builds of `nixie-wasm`; the crate's default-feature
   build; workspace rustdoc.
6. Then the crates' tests, the fast gates (`clock`, `env`, `dead-state`,
   `cite`, `fields` … all `just`), and the ratchet re-recorded per commit.

Three registries under the scratch directory decide what the repair may
delete: `gated-names.txt` (behind `cfg(test)`: an item naming one is gated
in its turn), `gone-names.txt` (deleted by hand: a test naming one goes) and
`dead-names.txt` (deleted by the loop: a test naming one stops the loop for
review, because a count can only ever delete). A module dropped by hand must
land in the second before the next compile – `post.py drop-module` does it.

After the hand passes, read `unreached-list.json`: the public items the
harness unit alone condemned, left in place. To prune them is the issue's
ask, but it is a decision per crate (and the specification is consulted
first: the tactic combinators were such items).

## What it left

The worktree `/media/data/proj/nixie-wt-129` (branch
`refactor/129-pub-items`) with its `target/` (check, clippy, rustdoc and
test artifacts: about 6 G). Remove it with `git worktree remove
/media/data/proj/nixie-wt-129` when the branch lands or the disk is wanted;
nothing in it is not on `origin`.
