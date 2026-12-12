# Handoff – issue #135: the duplication and refactoring audit, wave 1 begun

**Handoff** – 2026-12-03, on `main` after the commit that follows `e8e88460` (the first session started
at `138078f5`, one studies commit after `a158414f`; a second session the
same day continued from `5ede3faa`). Issue #135 is the
umbrella of the audit at `9066b186`: eight child issues (#127–#134) in
four waves, every one a deduplication whose bar is `just verify` and
`just test` green with zero verdict change. This page says what landed in
the first session – seven commits, 49 files, +765 / −2 564 lines, every
step pushed to `main` as it was verified – where each child's acceptance
stands, the three verdicts the session recorded against the issue's own
proposals, the verification protocol that replaced a quiet machine, and
what the next session should read first.

## What landed

| commit | child | what |
|---|---|---|
| `28da7264` | #128 step 1 | `check_core_solving`'s eleven 35-argument `TheoryManager::new` calls take the manager from one `theory_manager!` macro; the six theory resets go through `Solver::reset_theories_for_round`, which `rebase_theory_state` is plus the clear of the derived reasons (−355) |
| `f42a19ce` | #127 part 1 | `ematching::substitution::apply::rebuild` delegates to `TermManager::rebuild_children_with` after its no-child guard (−647); the helper takes its child map by `impl Fn`, not `&dyn Fn` – a measured cost, below |
| `db595feb` | #132 part 1 | each `nixie-sat` preset is `SolverConfig::default()` plus the fields it sets (5 to 12, was 54 written out; −494), the delta of each pinned by `test_preset_deltas_from_default` |
| `566bc2a3` | #132 part 2 | the five exact function clones of `nixie-core`: `select_instantiations` a provided trait method, `Parser::with_recovery` = `new`, `project_datatype` = `project_array`, `apply_with_manager` = `apply`, `rat_val` = `as_rat` (−125) |
| `e157049c` | #132 part 3 | the library crates' clones: one `write_varint` for DRAT and LRAT, one odometer `advance`, one `mbqi::is_ground_constant`, one `maxsat::solver_without` behind both `block_hitting_set`s, `encode` on `sorts::variant_ctor_payload` (−53) |
| `df48ce22` | #132 part 4 | the tooling crates' clones: `strip_wrapped` / `split_top_level` in `nixie_proof`'s root, `strip_comments` in the `nixie` binary's root, `parse_sort` in `nixie_smtcomp`'s root (−75) |
| `58c94997` | #130 part 1 | one `LruCache` (`nixie_core::lru_cache`, public; the theories copy was the superset) for the simplifier's memo and the EUF explanation cache (−257); `nl_preprocess` and `nl_eval`'s bignum path fold `div` / `mod` through `nixie_math::rational` |
| `693e32da` | fix (#136) | a substitution reaches the children of `ff.add` / `ff.mul` / `ff.neg` / `ff.bitsum` – `rebuild_children_with` had handed `intern_ff_substituted` the node with its original children (found in #127 part 1; pinned by a test that fails without it) |
| `5bdeeaae` | fix (#137) | the linux-x86_64 parity snapshot is committed and `.gitignore` stops ignoring the snapshots the methodology says are tracked – a fresh checkout failed three `nixie-z3-parity` tests |
| `6569f0a0` | docs | `enable_failed_literal_probing` is `false` by default; its doc said `true` |
| `1d9442a9` | #127 part 2 | one walk, `equality/walk.rs::terms_equal<M: BinderMode>`, behind `structurally_equal` and `alpha_equivalent` (two 128-arm copies; −395); a mode supplies the `Var` and binder correspondence – `Strict` with `()` for state, `Alpha` with the `AlphaEnv` |
| `e4da1396` | #127 part 3 | `TermKind::try_visit_children_mut` / `for_each_child`, the exhaustive mirror of `get_children`, and `import::remap` through them (603 lines of per-field arms → the generic walk plus the names, sorts and fields a kind carries; −511) |
| `26e143c1` | #132 part 5 | the SMT-LIB printer's 111 plain operator arms through `write_unary` / `write_binary` / `write_ternary` / `write_nary` (−363) |
| `c524ae6d` | #132 part 6 | the wasm term builders' 27 `mk_*` methods through five helpers, every error message kept (−217) |
| `50625232` | #132 part 7 | `process_single_file`'s SAT configuration built once for the DIMACS and SMT paths (`sat_config_for`) |
| `f8b6a627` | #128 step 3a | `check_core_solving`'s prelude as four phase helpers (`check_front_ends`, `preprocess_and_axiomatize`, `difference_logic_routing`, `solve_fast_paths`); the function is the CDCL(T) loop alone |
| `bc375536`, `0f399cd1` | #129 nixie-opt | `rc2_enhanced` and `pmres_enhanced` deleted with their tests (960 lines); the second commit is the `lib.rs` half the first left out (below) |
| `9957dd5e` | #129 nixie-proof | `isabelle_enhanced`, `coq_enhanced`, `lean_enhanced`, `sat_integration` deleted (1 694 lines); the `sat-integration` feature and the `nixie-sat` edge with them; the architecture page regenerated |
| `07650146` | #129 nixie-theories | `fp/interval_arithmetic`, `fp_interval_prop`, `bv/simd_ops` and four character `Default` modules deleted (1 513 lines), the `Default` impls moved beside their types; `fp/model_finder` kept – it is where `Goal::try_fp_model_sat` lives |
| `e23f6b93` | #129 nixie-math | eleven uncalled modules deleted (6 112 lines), the foundations page's module table updated |
| `48ffc54e` | #129 nixie-core | 23 uncalled modules deleted (12 136 lines): the shadow tactic passes, the parallel e-matching machinery, the QE passes without a test, `ast/{lazy_eval,proof_transform,term_hash}`; ratchet 5 177 / 62 |
| `a20552c3` | #129 nixie-sat, nixie-solver | `clause_pool`, `gate_extraction`, five `conflict/*` explainers and `debug/model_min` deleted (3 851 lines); ratchet 5 129 / 54 |
| `d98b6623` | #129 nixie-math | `buchberger_enhanced` and `cutting_planes_extended` deleted (745 lines); `bv/bitblast_advanced` kept for #138; ratchet 5 112 / 52 |
| `4bdeba00` | #129 bucket B | 34 intra-crate-only modules → `pub(crate)`, `dead_code` then named 30 items (the SIMD modules, the Sturm counter, MBQI's bounded checker; −2 499); 13 stay `pub` for their own tests / examples; ratchet 5 013 / 13 |
| `7d955465` | #129, #132 | `normal_forms::{to_cnf, is_cnf, extract_cnf_clauses, to_dnf, is_dnf}` and `nixie_proof::cnf` + `resolution` deleted (−2 078); `to_cnf_tseitin` is the CNF that stays |
| `8d1e25a3` | #129 | the `#[allow(dead_code)]` audit: 100 sites outside tests → 3 (two reasoned in `server.rs`, the wasm module-level one gone); `learning`, `pool` modules and ~60 unused items deleted (−2 103); #144 filed; ratchet 5 007 / 13 |
| `6b188e82` | #130 part 3 | the preludes: eight shared names public in `nixie_base::prelude`, re-exported by name per crate (+141 / −131); `nixie-math` kept its own (no edge) |
| `6eeae8f2` | #131 part 1 | the BV division circuit encoded once (`encode_div_rem`), four operators call it (−169); `tests/bv_division_semantics.rs` pins every triple at widths 1–4 and pairs to width 64; trajectory moves on division cells (verdicts identical, 0.9685 geomean over 48) |
| `3a65d99d` | #131 part 2 | one `rdiv_leaf` (a `PolyVarSource` default) and one generic `extract_poly_atoms` (−93); counter-identical, 1.0002 |
| `4a3616e0` | #131 part 3 | `ania_ground`: one `GroundProblem` behind both deciders (`boxes` reports the overflow; only the budgeted caller refuses); counter-identical on 25 + 12 ANIA cells |
| `29638e7c` | #131 part 4 | the array ground-check evaluators share one `Evaluator` + `walk` (the sort keeps `Value` / `Frame` / `Position` / `open_*`); counter-identical, 1.0004 |
| `02494b51` | #131, #132 | the four inequality assertions: one `assert_bound` over an `Ineq` (−60); counter-identical, 1.0002 |
| `421c2598` | #131, #132 | `gate_and` / `gate_or` / `gate_xor`: one `gate` over a `Gate`; the bitwise triples in `solver.rs` and `aig_builder.rs`: one body each (−51); counter-identical, also on 53 division cells |
| `9c8ebcb4` | #131, #132 | `MemberStore`'s three binary propagators: one scaffold over a `BinOp` (−48); counter-identical, 1.0005 |
| `776e8297` | #133 | **items 1–3 met as far as they are deletions**: the four term-level evaluators fold through the constructors (`776e8297`, `569f16fb`, `5ca744e4`, `1b27ad68`); three unchecked-arithmetic bug classes fixed on the way. **Open, needs a maintainer decision**: the three value-level combiners (~900 lines over three value types with three precision policies) – the parametric `Numeric` proposal is on the issue; do not start it without the nod |
| `569f16fb` | #133 | the model checker's `Rational64` folds are checked, overflow is the constructors' (exact); `Neg` and the four comparisons are the constructors' (−17); fixes a wrap that MBQI's verdict trusted |
| `5ca744e4` | #133 | model completion's `eval_to_const` folds through the constructors (18 000-tree differential); fixes unchecked `Rational64` sums in the code that writes model values (−31) |
| `1b27ad68` | #133 | the two odometer enumerators are one; the integration's three `simplify_*` folds are the constructors' (−82) – item 3 met |
| `5ebb9860` | #132 | the secondary list, first half: `rewrite_and` / `or`, the six FP predicates, the two quantifier constructors, the parser's `expect_*`, the facade's `assert_*` – one body each (−94); counter-identical, 1.0004 **Secondary list met** (`5ebb9860`, `c373523c`, `4db182af`), except the `ematching/{trigger,pattern}.rs` walks, which share nothing a deletion can reach (different child lists and containers). |
| `c373523c` | #132 | `qe_lite`'s two quantifier loops, `cooper.rs`'s copy of `find_var_sort`, the two De Morgan validators – one body each (−36); counter-identical, 1.0003 |
| `4db182af` | #132 | the four prefix / suffix checks – one body per rewriter over a shared `End` (−5); counter-identical, 1.0000 |
| `a128fa33` | #134 | **criterion 1 met – every listed god struct under the ceiling and ratcheted**: `TheoryManager` 37, `EufSolver` 38, `BvSolver` 39, `Simplex` 37, `NlsatSolver` 38 (`a128fa33`, `155a5f7e`, `d6c8af0a`, `5e45586e`, `e8e88460`), with the dead-state gate and one function split (`389f72a5`). **Open**: the CLI `Args` (91; `#[command(flatten)]` sub-structs – in #125's path), the sequential-procedure splits (`synthesize_sort`, `go_inner`, #128's loop: context-struct designs) |
| `155a5f7e` | #134 | `BvSolver` 51 → 39: `Budget`, `Caches`, `GateHashes`, `ExternalBuild`, `ModelSnapshot` in `bv/solver/state.rs`; `just fields-gate` ratchets `bv=39`; counter-identical (25 cells 1.0003, 53 division cells 1.0013) |
| `d6c8af0a` | #134 | `Simplex` 44 → 40: `S6Candidates` in `arithmetic/simplex/state.rs`; ratchet `simplex=40`; counter-identical, 1.0004 |
| `389f72a5` | #134 | `encode_depth_uncached` 997 → 551 lines: its six large arms are named methods, moved whole; counter-identical (25 cells 1.0003, 53 division cells 1.0007) |
| `bd45d91f` | #134 | 22 written-never-read fields deleted across five crates (−135); `scripts/dead_state.py` + `just dead-state-gate` in `audit` and `verify`; 7 910 tests, counter-identical, 1.0003 |
| `5e45586e` | #128, #134 | `TheoryManager::new`'s 35 parameters → `TheoryHandles` / `AtomTables` / `Round` / `Accounting`; 69 → 52 fields; counter-identical, 1.0003 |
| `e8e88460` | #134 | `TheoryManager` 52 → 37: `SatAssignment` and `ScopeMemos`; **all five god structs under the ceiling**; counter-identical, 1.0004 |

Every commit carries its own measurements; the protocol is below.

## Where each child's acceptance stands

| child | state |
|---|---|
| #128 | **step 1 met**: `TheoryManager::new` is called from one place (a macro – why, below); the resets go through one method. **step 3 half met** (`f8b6a627`): the prelude before the loop is four phase helpers of 73–353 lines; `check_core_solving` is 1 270 lines, the CDCL(T) loop whole. **Open**: the loop's own split into rounds – its phases share a dozen locals (the theory manager, the MBQI and refinement counters), so each extracted round would take them as parameters or they become a `Rounds` struct; and step 2 (the 35 positional parameters grouped) **Step 2 met** (`5e45586e`): the thirty-five parameters are four named groups. **Open**: the loop's split into rounds (a context-struct design). |
| #127 | **parts 1–3 met**: `apply.rs::rebuild` has no `TermKind` table; `structurally_equal` and `alpha_equivalent` share one walk; `TermKind::try_visit_children_mut` / `for_each_child` exist and `import::remap` uses them. **Open**: the other child-pushing walkers the issue lists – none is a pure child walk (the bit-blaster's collector skips the string and FP kinds on purpose; the fingerprinter hashes payloads in a variant-specific order), so each is its own verified step – and the iterative stack-machine boilerplate (39 `enum Frame`…) |
| #132 | **the 13 exact function clones: met** (all thirteen, four commits); **the printer, the wasm term builders and `process_single_file`: met** (`26e143c1`, `c524ae6d`, `50625232`). **Moved**: `cnf.rs` / `dnf.rs` have no caller anywhere, so there is nothing to deduplicate into use – #129's to decide. **Open**: the symmetric operator / rewriter pairs (secondary). **Moved to #129's bucket**: the `cnf.rs` / `dnf.rs` duals (911 lines) have no caller anywhere in the workspace (`to_cnf` / `to_dnf` / `is_cnf` / `is_dnf` / `extract_cnf_clauses` are named by no file outside the two), so they are an uncalled module pair to decide on under ADR 0023, not a dedup – unless the published surface is meant to keep them |
| #130 | **LruCache met** (one implementation, both callers). **Partly met, by design**: the Euclidean `div` / `mod` – the two `nixie-theories` sites read `nixie_math::rational`; `mbqi::counterexample::euclidean_div_rem` stays because `nixie-solver` has no edge to `nixie-math` on the architecture page and `nl_eval`'s i64 fast path stays (a measured 14 % of a QF_NIA profile). **The preludes**: met for four of five crates (`6b188e82`) – `nixie_base::prelude` is public and `nixie-core` re-exports it, so `nixie-theories` reaches it through its one edge; `nixie-math` keeps its own for want of a `nixie-base` edge (the architecture page's call). Two Rust rules met: a glob import does not chain through a glob re-export (re-export by name), and the `vec` macro re-exported by name through a glob is ambiguous against the prelude's (so `Box` / `format` / `String` / `vec` / `Vec` stay each crate's one line). **Open**: nothing on this issue's own list. **Not done, verdict below**: the three `UnionFind`s |
| #129 | **bucket A swept through seven crates** (opt, proof, theories, math, core, sat, solver): ~26 250 lines of uncalled modules deleted with their tests, every deletion confirmed by the compiler with the whole workspace building under `--all-features` and `--no-default-features` and rustdoc's links resolving; `just audit-pub` ratcheted 5 418 / 108 → 5 129 / 54. **Kept, with the reason in the commit**: `fp/model_finder` (holds `Goal::try_fp_model_sat`), `relation_factor` (two examples), `arith_bounds` / `bvarray2uf` / `lia2card` (registered tactics), `qe/arith/virtual_term` (called), and the modules with a test but no product path – the QE trio and `bv/bitblast_advanced` – for which #138 asks wire-up or delete. **#143** is the follow-up the deletions owe: each deleted module's technique ported into its live sibling and measured; every module reads at `6ffb4339`, the last tree before the sweep. **Bucket B**: 34 modules narrowed; 13 stay `pub` for a caller the script cannot see (a crate's own `tests/`, `benches/`, `examples/`). **The `dead_code` allows**: audited (`8d1e25a3`) – 100 sites outside tests to 3, each remaining one with its reason in the code (`server.rs`'s two `timeout_ms`, #144); `cnf.rs` / `dnf.rs` deleted (`7d955465`). **Open**: the ratchet's items half (5 007, mostly the published surface) – the intra-crate-only `pub` *items*, the next narrowing |
| #131 | **items 1–4 met, and item 5's deduplicable half**: the division circuit once (`6eeae8f2`), the NLSAT leaf and extraction once (`3a65d99d`), `ania_ground`'s `GroundProblem` (`4a3616e0`), the ground-check walk once (`29638e7c`), the inequality assertions (`02494b51`), the BV gates and bitwise triples (`421c2598`), the set propagators (`9c8ebcb4`). **Deliberately left**: the FP `ground_check.rs` comparison arms (inside a 770-line model-check function, soundness-critical, their own step) and `set/operations.rs` (its three structs share only their signatures – not a dedup) |
| #133 | **steps 1–2 met**: three of the five evaluators (the term-level ones) fold through the constructors (`776e8297`, `569f16fb`); two unchecked-arithmetic bug classes fixed on the way. **Open**: the three *value-level* combiners (`nixie-core`'s `combine.rs` over `Value`, `model_eval.rs` over `EvalVal`, `model_certify/eval.rs` over `CertValue`) – a precision-policy decision, not a deletion; and the ~211 shared lines between `counterexample.rs` and `integration/mod.rs` (item 3), not yet measured |
| #133, #134 | not started |

## Three verdicts against the issue's own proposals

1. **The `TheoryManager` factory is a macro, not a method** (`28da7264`).
   The issue proposes `Solver::make_theory_manager(&mut self, …) -> TheoryManager<'_>`;
   the compiler refuses it: the returned manager would borrow the whole
   `Solver` for its lifetime, and `check_core_solving` keeps using
   `self.mbqi`, `self.sat`, `self.user_state`, `self.config.knobs` beside
   a live manager (13 borrow errors). Expanded in place, the field borrows
   stay disjoint as they were. Grouping the borrowed fields into a
   component – ADR 0029's shape, #128 step 2 / #134 – is what would make a
   method possible.
2. **`rebuild_children_with` took `&dyn Fn`, and it cost** (`f42a19ce`).
   The first delegation measured +0.22 % on two LIA cells (`problem__001`,
   `10-13.slack`), stable across runs while the baseline's own counts moved
   under the load: one indirect call per resolved child. `impl Fn` removed
   it (0.9999 / 0.9994, geomean 1.0000) for this caller and the four others.
3. **The three `UnionFind`s are not one structure; leave them.**
   `nixie-sat/src/els.rs` is a dense `Vec<Lit>` on the SAT preprocessor's
   path with union by rank and recursive path compression;
   `bv/word_level.rs` is `FxHashMap<TermId, TermId>` by rank without
   compression; `proof/rules.rs` is `HashMap<String, String>` with no rank
   and an iterative walk that materialises self-parents. The tie-break of
   `union` picks the representative, which the callers read, so the search
   trajectory depends on each copy's exact rule; `nixie-theories` has no
   `nixie-base` edge besides. A generic with three parameterised union
   rules saves ~100 lines for a measured risk on a hot path.

## Seen on the way

* `TermManager::rebuild_children_with`'s `FfAdd` / `FfMul` / `FfNeg` /
  `FfBitsum` arm calls `intern_ff_substituted(kind, sort)` with `kind`
  as received – its children **not** passed through `sub` – while that
  helper's contract ("rebuild a finite-field node whose children were
  substituted") expects the caller to have substituted them in `kind`
  first. So a substitution under an FF operator leaves the original
  children in place, the class of bug the old `apply::rebuild` doc warned
  about for other operators. The old `apply::rebuild` had the identical
  arm, so the delegation preserved it exactly; whether any caller
  substitutes under an FF operator today was not checked (no test in
  `query/tests.rs` does). Filed as #136, fixed in `693e32da`, closed.
* `SolverConfig`'s doc for `enable_failed_literal_probing` said "Default
  true"; `Default` sets it `false`. Fixed in `6569f0a0`.
* The "pre-search factoring on" comment was pasted above
  `enable_factoring: false` in nine presets, contradicting the value; it is
  kept once, on CaDiCaL's `true` (`db595feb`).

## The verification protocol (the machine was not quiet)

Another project's build held the load at 11–27 on 20 cores for the whole
session, so wall-clock and the nextest caps were unreliable and the
standing gate's counters were the measure:

* **Baseline**: `cargo build --release -p nixie-cli` from the tree before
  the step, kept under `precompile/<sha>/nixie` (the convention of
  `guides/precompile-cache.md`); the candidate from the tree after.
* **Paired probes**: `SMT_CORPUS=/media/data/proj/nixie/smt-lib/non-incremental
  bench/perf_gate/smt_probe_ab.sh <candidate> <baseline>` – the 17 SMT
  probe cells and the 8 array cells, verdicts and
  conflicts / decisions / propagations / theory_props required identical,
  instruction geomean printed. Every step: 25 of 25 counter-identical;
  geomeans 1.0000–1.0006, with two runs of one binary giving 1.0004 under
  the same load – the noise floor here.
* **Gates**: `just verify` green after every step (run with
  `CARGO_INCREMENTAL=0` after the target's incremental cache reached 12 G
  on a full volume; same checks, no cache).
* **Tests**: the touched crates' suites after every step; the full `just
  test` once at the end (below). The load timeouts: `odd_width_identity_pairs_hold`,
  `memory_alias_shape_converges`, `memory_alias_shape_with_guard_clauses_both_polarities`
  and `order_network_random_differential` time out on this machine under
  this load **with and without the change** (the first three were run on
  the pristine tree as a control: identical timeouts).

`just test` twice in full: at `58c94997`, 11 734 of 11 752 pass with the
four load timeouts and the three parity-record failures (#137, fixed
after); at `a20552c3`, the end of the second session, 11 318 of 11 322
pass, 0 fail, the same four timeouts under a load of 10–13 (the count fell
by the deleted modules' tests). Each step in between ran its crates'
suites and `just verify`. The four timeouts are the machine's, not the
tree's: three of them were run on the pristine tree as a control, twice,
and timed out identically.

* `bench/z3_parity/tests/cross_env_verdict_agreement.rs` requires a
  *committed* `bench/z3_parity/results.<os>-<arch>.json` ("its
  disappearance is a real regression"), while `.gitignore` line 10
  ignores `bench/z3_parity/results.*.json`. The primary checkout passes
  because `results.linux-x86_64.json` sits there, ignored; a fresh
  checkout – this worktree, a clone – fails three tests. One of the two
  has to give: `git add -f` the record, or narrow the ignore to
  `results.json` (which the test already excludes as scratch).

**Two measurement traps met on `4bdeba00`**: the CLI binary is package
`nixie-cli` (`cargo build --release -p nixie-cli`; `-p nixie` is the facade
lib and leaves the old binary in place), and both sides of an A/B must be
built with the same command – a baseline taken from another worktree's
`target/` (`just build-release`, `--workspace --all-features`) measured
1.036 against a candidate that was, same-flags, 1.0000. Check the binary's
mtime against the clock before believing a probe.

**Disk**: the shared volume filled a second time on `8d1e25a3`'s step.
`target/debug/build` holds 22 GB (per-crate build-script outputs, 1.6–4.8 GB
each) and `target/debug/incremental` 10 GB after a few `cargo check` runs
without `CARGO_INCREMENTAL=0` – deleting the incremental dir freed 10 GB
at once. Run every cargo command, `check` included, with
`CARGO_INCREMENTAL=0`.

**The primary checkout may not fast-forward**: the #125 session works in
`/media/data/proj/nixie` itself and sometimes holds a local amended commit
(`19b1fc8d` at the time of writing) – leave it; sync the worktree instead.

**The release build's fingerprint can go stale under this workspace's
custom `target/release/build/<crate>/<hash>/out` layout**: a `cargo build
--release -p nixie-cli` that finishes in seconds and leaves the binary's
mtime unchanged did not build (`8d1e25a3`'s and `6b188e82`'s steps). Run
it with `-v` once when it looks too fast, and check the mtime.

**A probe A/B on a changed encoding needs cells that exercise it**: the
25 standing cells divide never, so `6eeae8f2` looked counter-identical
until 101 division cells were written for the purpose
(`/tmp/divcells`, regenerated by the commit message's recipe: one
`(--conflict-limit N)` cell per operator and width). For a circuit, the
proof that matters is semantic – the exhaustive accepted-set test – not
counter identity.

**A backgrounded `cd … && nohup … &` backgrounds the `cd` too**: the
commands that followed ran in the primary checkout (`/media/data/proj/nixie`)
and built its `target/` once. Write `(nohup … &)` on its own and `cd`
before it.

## What the evaluators taught (#133)

* **`TermManager`'s builders are the one constant folder** – the header of
  `ast/manager/builder.rs` says so, and it is true: exact `BigInt` /
  `BigRational`, Euclidean `div` / `mod`, zero divisors symbolic, mixed
  sorts ordered. An evaluator that folds "manually over a subset, else the
  builder" *is* the builder; prove it with a differential over exhaustive
  small domains and random wide ones (the recipe is in `776e8297`'s message),
  then delete.
* **Unchecked `Rational64` arithmetic in an evaluator is a soundness bug
  waiting for a release build**: it panics under `debug-assertions` and wraps
  silently without them, and MBQI trusts the wrapped value. Grep for `sum +=`,
  `*= `, `- v` and `x - y` on `Rational64` in anything that evaluates a body;
  `569f16fb` fixed the model checker's, `776e8297` the get-value path's. The
  three value-level combiners say they are checked (`combine.rs` reports an
  error, `model_eval.rs` falls back to an exact big value) – the certifier's
  (`model_certify/eval.rs`) has not been read with that question yet.
* **Upstream moved twice during one step** (#125's fifth and sixth blocks):
  fetch before committing, rebase, rebuild the baseline from the primary
  checkout (fast-forwardable again) and re-probe. And when `just verify`
  fails in a file you did not touch, check `git log -1 -- <file>` before
  believing it is yours – `47d90f50` landed `provecheck.rs` unformatted and
  the next upstream commit formatted it again.

* **Two more load-sensitive tests**: `qfidl_dl_regressions::qfidl_qlock_11_base_is_unsat`
  and `uflra_quantifier_regressions::set9_family_answers_sat` fail under a full
  parallel `nixie-solver` run when the 20-core load average is ~25 (the machine
  is shared); each passes alone in 3.5 s / 38 s and on a quiet rerun. Run the
  failing test alone before believing a regression.
* **Never put a line count in a title without `git diff --numstat` per file** –
  three titles in a row were off (a two-file stat read as one file's).

## Component extraction, the recipe that works (#134)

`scripts/solver_fields.py` names the single-owner fields per file; a
component is the group with one concern. The extraction is scripted: cut
the fields with their docs out of the struct, write them into
`<solver>/state.rs` as `pub(super)` fields, rewrite `receiver.field` (any
receiver, whitespace allowed between them – rustfmt splits `self` onto its
own line) in the module's files only (the FP solver has a `last_sat_model`
of its own), and check the constructor for values a derived `Default` would
change (`atom_epoch: 1`, `s6_all: true`). A new file in `nixie-theories`
needs `Vec` from the crate prelude under `no_std` only:
`#[cfg(not(feature = "std"))] use crate::prelude::Vec;` – `just verify`'s
`no_std` check fails without it and `-D warnings` fails with it under `std`.

## The CLI `Args`, measured for the next session (#134)

92 fields, ~240 `args.` sites (`main.rs` 142, `processor.rs` 58, `format.rs`
17, `tptp.rs` 11). The groups are the option-name prefixes (output, solve,
server, portfolio, proof, checkpoint, cubes, reports); `#[command(flatten)]`
keeps every option's name and regroups `--help`, which no test snapshots.
It was #125's most-touched file in the week to Dec 5; take it when that
session is quiet, fetch before and after.

## Cutting a field that carries a `#[cfg]` (#128)

`TheoryManager.deadline` had `#[cfg(feature = "std")]` between its doc and
its name. Cutting the doc and the field left the attribute behind, and it
attached to the next item: first the struct's next field, then the
constructor's next initializer – so under `no_std` alone the manager lost
`assigned_pol_gen`. The `std` build was fine. When a cut removes a field,
look for an attribute line directly above it; and trust `just verify`'s
`no_std` check to find the one you miss.

## Written but never read (#134)

`dead_code` sees `self.queue.clear()` and `self.counter += 1` as uses. The
first four such fields were found by hand through the single-owner census
(a field with one reference, and that reference a write); the gate
`scripts/dead_state.py` finds the rest: cleared-only anywhere in the crate,
or assigned-only in a struct without `Debug`. Three false-positive classes
it must avoid, each met on the way: `insert()` whose return value is the
read (`Survey.seen_*`), alias fields written through for their owner
(`PropagationQueue.published_head: &'a mut usize`), and anything read through
a `Debug` derive (the `*Stats` structs). A deletion cascades: the dead
cache's value type (`ModelProjection`), the key alias (`ArrayId`), the
prelude or `HashMap` import, the multi-line initializers that built the
discarded values – `just verify` under `-D warnings` names each leftover.

## A probe that passed a bug (#132)

The first draft of the unified connective rewrite answered `x` for `x ∨ ¬x`
(any non-`true` term read as `false`, so `¬x` fell to the identity arm).
`rewrite::bool::tests::test_or_tautology` failed; **the 25-cell probe was
counter-identical on that very build** – no standing cell reaches the shape.
The protocol is both gates: the unit suites first, then the probe. When a
step touches a rewriter, run its crate's tests before building anything.

## An incident, so it is not repeated

`bc375536` deleted two `nixie-opt` modules and left `nixie-opt/src/lib.rs`
naming them: the `git rm`s were staged, the `lib.rs` edit was not, and the
commit was made without a `git status` first. `main` did not build for
about thirty minutes, until `0f399cd1`. Every later commit in this audit
ended with `git status --short` empty before the push; a session that
lands by `git rm` + edit should `git add -A <crate>/` and check.

## The tracker

Every child issue carries a status comment with this page's facts (#127,
#128, #129, #130, #132; the roll-up on #135); #136 and #137 are closed;
#138 and #143 are open. A session that lands a step should add its line
to the child's comment as well as to this page.

## What the next session should read first

1. This page's verdicts, then the commit messages (`git log 138078f5..58c94997`),
   each of which states its own measurement and reason.
2. For #128 step 3 (the split of `check_core_solving`): the macro at the
   top of `nixie-solver/src/solver/check.rs` and `reset_theories_for_round`;
   the four refinement rounds that call the reset without the rebase keep
   their derived reasons deliberately (the comment on `rebase_theory_state`
   says so). A split must keep each round's borrow of `self` fields
   disjoint, which is why the rounds are inline today.
3. For #127 part 2: `nixie-core/src/ast/utils/equality/{alpha,structural}.rs`
   and the normalized diff method used on `rebuild` (strip `manager.` /
   `self.` and indentation, diff the match bodies) – the two differ in more
   than the issue says, so measure the diff before unifying.
4. For #130's preludes: `nixie-core/src/no_std/` against
   `nixie-base/src/no_std/` first; the architecture page has
   `nixie-theories` reach `nixie_base` through `nixie-core`, so the shared
   prelude is `nixie_base::prelude` re-exported by `nixie-core` (its stated
   role on that page) and the theories prelude is the thin re-export of that.

## What it left

The worktree `/media/data/proj/nixie-135` (branch `refactor/135-audit`,
identical to `main`) with its `target/` (debug + release, ~20 G) and the
step baselines under its `precompile/<sha>/nixie` (`138078f5` through
`e4da1396`; the later steps changed no native binary path or rebuilt on
the previous baseline).
Remove it with `git worktree remove /media/data/proj/nixie-135` when the
audit is done or the disk is wanted; the baselines are reproducible from
the commits. The primary worktree was kept on `main`, clean, after every
push.

## The sixth session (2026-12-12): the children closed

**Handoff** – on `main` at `f8d9e579`, after the commit that follows. Seven
children of #135 are closed; #129 stays open in another session's worktree
(`/media/data/proj/nixie-wt-129`, branch `refactor/129-items-rest`), which
this session did not touch. Every step landed as its own commit on `main`
with the paired SMT probe A/B against `precompile/efaff658/nixie` (the `main`
the session started from) counter-identical on all 25 cells, instruction
geomean 1.0003–1.0012.

| commit | child | what |
|---|---|---|
| `bb06b501` | #132 | `mk_and` / `mk_or` are one `mk_bool_nary<const IS_AND: bool>`; `ematching/{pattern,trigger}.rs` share `non_binder_children`, `non_binder_postorder`, `contains_bound_var_matching` and `non_binder_depth` in `ematching/mod.rs` (the `ematching` pair the fifth session left: the two walks differ only in their child function and bound-variable container, so the shared helpers are parameterized over neither – each calls the same non-binder child list) |
| `060d0210` | #131 | `fp/ground_check.rs`: the six conversion-chain scans are two helpers (`has_lossy_chained_conversion`, `has_simplified_lossy_chain`) over `terms_asserted_equal` / `eq_other` / `real_const_f64` / `loses_f32_precision` / `same_real_const`; the 1-hop equality lookups are `any_eq_class_member`; `find_fp_conversion_source` lost its redundant re-scan. `set/operations.rs` stays (three rule sets that share only signatures) |
| `e3dc850a` | #127 | `get_children` and `structural_children` delegate to `TermKind::for_each_child`; `postorder_dag(_with)` and `fold_dag_postorder(_with)` in `ast/traversal.rs` replace the hand-rolled `(TermId, bool)` stacks (`size_depth.rs`, `utils/stats.rs`, `interpolation.rs`, `ematching/mod.rs`, `context/recfun.rs`, `model_fmt/{mint,published}.rs`); the per-kind child tables of `stats.rs`, `tactic/bitblast.rs`, `encode_guards.rs`, `encode/skolem_candidates.rs`, `mbqi/model_checker.rs` and `string/ground_solver/mod.rs` are gone |
| `878b0653` | #127 | the fix below |
| `e72c19a2` | #128 | `check_core_solving` 1 300 → 159 lines over `CoreSolvingState`: `run_cdcl_t_round` (the one `TheoryManager::new` site; the `theory_manager!` macro is gone), `finalize_unsat_outcome`, `handle_lia_branch_refinement`, `handle_theory_refinements`, `finalize_qf_sat`, `emit_mbqi_instance`, `handle_mbqi_round`, `apply_mbqi_instantiations`, `handle_mbqi_unknown` |
| `a7b17ed6` | #133 | the value-level combiners: `nixie_core::ast::eval_ops` (in `ast`, not `model`: `model` is `std`-only and `model_eval.rs` is reached by the `no_std` build) holds the operator semantics once – `BoolOp`, `CmpOp` (with the strict-at-boundary policy as a parameter: the LP model's dropped δ), `eval_distinct`, `eval_int_div_euclid` over `nixie_math::rational`, `NumericPolicy` + `eval_arith`, and the `bv_fold`-backed `eval_bv_*`. `combine.rs` (`Fixed64Numeric`), `model_eval.rs` (`EvalValNumeric`) and `model_certify/eval.rs` (`CertNumeric`, the 4 096-bit budget) each keep their precision policy |
| `f8d9e579` | #134 | the CLI `Args` (92 fields) as 7 fields plus nine `#[command(flatten)]` groups in `cli_args.rs`; `synthesize_sort` (1 740 lines) as a 40-line driver over `SortSynth` and eleven helpers; `frames.rs::expand` (1 038) as a dispatcher over seven helpers; `encode.rs::go_inner` (3 167) as a 208-line dispatcher over `encode/{arith,funs,sets,records,quant,opaque}.rs` |

### The probe passed a bug, again

`e3dc850a` delegated `structural_children` to `for_each_child`
unconditionally. The old function had been deliberately narrower: it did
not descend into set, bag, finite-field or sequence constructors.
Descending, `dt_axioms` walked through `set.member` into tuple constructors
and emitted datatype axioms over tuples the set theory owns;
`finite_sets_relations::{join_value_prints, join_witnesses_freely}` then
declined the sort (`Unknown` where `sat` was due). The 25-cell probe was
counter-identical on that build – no standing cell reaches the shape. The
unit suite caught it; `878b0653` restores the exclusion in front of the
delegation. Same lesson as the fifth session's `x ∨ ¬x`: a child-set change
is a semantics change, and the unit suites are the gate for it.

### A trap in the tools: worktrees that share one `target/`

Every worktree of this session built into the primary's `target/`
(`CARGO_TARGET_DIR=/media/data/proj/nixie/target`) to spare the disk. Cargo's
dep-info paths are relative to the building checkout's cwd, so two checkouts
with the same sources are "fresh" in each other's directory: the last
builder's objects win, and a test binary's `env!("CARGO_MANIFEST_DIR")` –
which every `tests/main.rs` and `nixie-testcorpus` use to find fixtures and
corpora – points at whichever worktree compiled it last. Symptom, once that
worktree is removed: `[corpus-missing] external corpus file not present:
<removed worktree>/smt-lib/...` from the primary checkout, on tests that
pass in the worktree. The probe above was unaffected (it reads a release
binary built from the worktree that ran it), but a primary-checkout test run
after a worktree build is not evidence about the primary's sources.
Remediation used here: `cargo clean`, then the full suite from the primary.
Build a step in a per-worktree `CARGO_TARGET_DIR`, or clean after removing
worktrees, before believing a run from the primary.

### The landing bar at `f8d9e579`

* `just verify`: green in the landing worktree on the identical sources
  (`audit-pub` 2 812 items / 13 modules, `fields-gate`, `dead-state-gate`,
  `no_std`, both wasm32 profiles, `member-check`).
* `just test`, from the primary after `cargo clean`: 11 190 run, **11 188
  pass, 0 fail, 2 time out** – `bv_odd_width_blast_differential::odd_width_identity_pairs_hold`
  and `order::tests::order_network_random_differential`, the two the fifth
  session's record names on the pristine tree under this machine's load
  (load average 20–29 on 20 cores throughout). Neither finishes in 20
  minutes in a debug build here, alone.
* `just test-doc`: red on one doctest, `nixie-tla/src/slice.rs` (line 19) –
  its example expects a dropped disjunct to leave the other disjunct kept,
  while `slice` returns `None` when the projection says nothing, as the
  module's own doc says it does. It fails the same way at `05b262dd`, the
  `main` before this session; filed as #214.
* `bench/perf_gate/run_gate.sh` against `precompile/efaff658/nixie` (the
  pinned `750bab4b` predates every landing since and its trajectories
  differ): **PASS** – conflicts and decisions 1.000 on all nine cells,
  wall 1.01.

### What it left

Nothing: the six worktrees this session opened (`nixie-wt-{127,128,131,132,133,134}`
and the fix's `nixie-wt-127-fix`) are removed with their branches.
`precompile/efaff658/nixie` is kept as the baseline of this session's
probe. `/media/data/proj/nixie-wt-spacer-perf` (`perf/spacer-chc`) is not
this session's and was left alone.
