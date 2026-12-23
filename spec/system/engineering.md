# Engineering rules

**Scope.** How the tree is organised, built, linted, measured for size and
documented. Each rule names the decision behind it.

## 1. Workspace

1. **A bare `cargo build` pays for the library stack, the meta-crate and
   the CLI.** `default-members` is the set [`architecture.md`](architecture.md)
   §3 marks as built by default: a client of the solver (`nixie-heap`,
   `nixie-spacer`, `nixie-ml`), the TLA+ front end, the wasm `cdylib` and
   the tooling are built on request, and the README names the commands
   (ADRs [0009](../ADRs/0009-workspace-shape.md),
   [0021](../ADRs/0021-default-members-and-inheritance.md)).
2. **One lockfile, committed.** The workspace ships binaries and decides
   from benchmark deltas, so a fresh clone resolves the dependency versions
   the tree was verified against. Every bench crate is a workspace member
   (`publish = false`); only `fuzz/` stands alone, because cargo-fuzz needs
   a nightly toolchain.
3. **Every recipe selects the same package set** (`--workspace
   --all-features`), so artifacts are reused rather than recompiled per
   feature selection; `just t <pkg>` is the single-crate exception for a
   quick run.
4. **Profiles**: `release` is `lto`, one codegen unit, `panic = "abort"`,
   stripped, and it checks integer overflow: an integer that overflows
   aborts the run in every build, never a wrapped number the solver goes on
   with; `server` is `release` with `panic = "unwind"`, the profile the
   two servers are built and shipped with, because their request boundary
   turns a panic into an error response only when the panic unwinds (ADR
   [0024](../ADRs/0024-panic-policy-and-unsafe-policy.md),
   [`cli.md`](cli.md) §5); `competition` is `release` without the overflow
   check, for the competition binaries alone, and nothing that ships to a
   user is built with it (ADR
   [0032](../ADRs/0032-overflow-is-a-panic-in-every-build.md));
   `perf` keeps symbols; `dev` keeps line tables
   only, with debug info left in the object files; third-party crates
   carry no debug info in debug builds.
5. **Toolchain**: the MSRV is stated in `Cargo.toml` with the evidence for
   the floor (the language features the tree uses) and is lowered only when
   those uses are removed. Every member inherits it, with `version` and
   `edition`, from `[workspace.package]`; `just manifest-gate` fails on a
   member that writes its own. `.cargo/config.toml` sets rustdoc's
   warnings-as-errors and nothing else: a linker flag is the crate's that
   needs it, and `target-cpu` is a local opt-in, never a committed
   default (ADR [0021](../ADRs/0021-default-members-and-inheritance.md)).
6. **A new member** is added to a group of the architecture page's
   generator, or `just doc-gate` fails: the page cannot omit a crate.
7. **Every member builds alone, with the solver as shipped.** A package
   built with `-p` is resolved on its own and gets only the features its
   own dependency declarations ask for, which a `--workspace` build never
   sees. A member that depends on `nixie-solver` and runs on a host asks
   for `std` and `nlsat` in its manifest – without `nlsat` the honesty
   gate answers `unknown` for nonlinear atoms, so less is a different
   solver; the roots of the `no_std` configuration ask for neither and
   are the named exceptions, and a consumer that wants less says so with
   its reason. `just member-check` builds every member alone and reads
   the resolved features back from cargo (ADR
   [0020](../ADRs/0020-member-builds-alone.md)).
8. **A build leases a slot of the shared pool.** In the development
   shell `cargo` is the shim `scripts/cargo-slot/cargo`: a build, a
   check, a clippy run or a documentation build leases one of the pool's
   two build directories, compiles there and links its final artifacts
   into the invoking checkout's `./target`, so every checkout of the
   repository shares what it compiles. A build that finds every slot
   leased waits in the queue; exit status 75 is the queue's refusal, not
   a failure, and the build is submitted again. The pool is not left to
   dodge a wait (`CARGO_TARGET_DIR`, `CARGO_BUILD_BUILD_DIR`,
   `--target-dir`, `NIXIE_CARGO_SLOTS=0`): those are for what cannot
   build in a pool – a fuzz target, Miri, a gate that reads what the
   compiler emits into a directory it names – and for the escape hatch a
   handoff names. Tests run from a nextest archive (`just test`,
   `just t <package> [filter]`), which gives the slot back before the
   tests run; the shim refuses `cargo test`, and a doc test holds its
   slot for its run. The pool is collected with `just cargo-slots-gc`
   and never deleted by hand (ADR
   [0033](../ADRs/0033-shared-build-slots.md)).

## 2. Module layout

1. **A parent module file holds types, configuration, construction and
   module declarations.** The methods of a large `impl` live in child
   files that open with `use super::*;` and continue the `impl` under a
   concern name. The split is by method at item boundaries.
2. **A method's visibility is the narrowest its callers need after a
   move**; the types it takes or returns widen with it, and a private
   helper only tests use moves into the test file.
3. **Test modules live in files of their own**: `foo.rs` keeps its tests in
   `foo/tests.rs` (or `foo/<name>_tests.rs`), never inline in a production
   file. The two exceptions are a module loaded through `#[path]` (its
   child modules resolve relative to that file) and `src/bin/*.rs` (a
   `tests.rs` there would become a binary).
4. **Ceilings**: no production file exceeds 5,000 lines; a parent module
   that reaches the ceiling is split by rule 1 rather than grown
   (ADR [0012](../ADRs/0012-module-layout.md)).
5. **A `Solver`'s state is components by concern.** Each `Solver` keeps
   at its top level only the state every part of it shares, and stores the
   rest as one component per concern in its `solver::state` module; a new
   field joins the component that owns it, never the parent, and a
   component owns its `reset`. The two `Solver` structs' field counts, and
   their `pub(super)` counts, are a ratchet (`scripts/solver_fields.py`,
   `just fields-gate`) that may only fall, and the gate fails on a
   component above 40 fields (ADRs
   [0029](../ADRs/0029-solver-fields-are-components.md),
   [0030](../ADRs/0030-theory-passes-live-with-their-theory.md)).
6. **A public module of a library crate has a caller or a stated reason**
   ([`term-language.md`](term-language.md) §1) – the rule of
   `nixie-core`, applied everywhere by the dead-code gate and by the
   public-API ratchet, which reports a `pub mod` no other crate names; a
   module with neither is deleted with its tests, not kept as capability
   (ADR [0023](../ADRs/0023-dead-modules-are-deleted.md)).

## 3. Lints

1. **Every member inherits the workspace lint table** (`[lints]
   workspace = true`); a crate-level opt-out of a workspace lint is a
   decision, recorded in the crate's manifest with its reason.
2. **Warnings are on, and what they name is deleted, not allowed.**
   `dead_code` and `unused_variables` warn in every crate and `just
   verify` denies them at the rustc level; an opt-out that remains carries
   a `reason`.
3. **Panics**: `unwrap()` is denied; `expect` and `panic!` are warnings that
   the lint gate forces to print on every run, each carrying a message
   naming the invariant that failed; an intentional one is written
   `#[expect(clippy::expect_used, reason = "…")]` – reviewed once, silent
   after (ADR [0008](../ADRs/0008-lint-policy.md)).
4. **Public API ratchet**: `scripts/unreachable_pub.py` + `just audit-pub`
   count the public items no other crate names – and not a type that is
   only the type of a public field of an item another crate names, which
   is reached with it; the count may fall freely and may not rise above
   the ceiling recorded in the recipe. The number is a ratchet, not a
   target – the report is what a reader uses.
5. **Documentation**: a public item of a crate with `#![warn(missing_docs)]`
   carries a doc comment; a module allowed to lack them says why.
6. **Unsafe**: a library crate denies or forbids `unsafe_code` at its
   root, and a file that needs an `unsafe` block opts out with
   `#[allow(unsafe_code, reason = "…")]` and a safety comment on every
   block. The opt-outs are an audited list, kept in
   `scripts/unsafe_optouts.py` and checked by `just unsafe-gate`: an
   opt-out without a reason, or in a file outside the list, fails. The
   list is the SAT core's clause arena and the cursor, trail and session
   kernels that index it; the CLI's AVX2 DIMACS fast path (`FlatCnf`) is
   `unsafe` outside any library crate, which is why that path is not in
   `nixie-sat` (ADR [0013](../ADRs/0013-cli-features.md)). A new `unsafe`
   block joins the list in the same commit. No page and no README says
   "guaranteed": the policy is what the tree has (ADR
   [0024](../ADRs/0024-panic-policy-and-unsafe-policy.md)).
7. **Thread state**: a `thread_local!` or an interior-mutable `static`
   in a library crate is a diagnostic counter, a recursion-depth guard or
   the memo of a pure function, and its declaration carries a
   `// stateless:` reason saying which; `just state-gate` fails on one
   without it ([`solver.md`](solver.md) §4.5, ADR
   [0025](../ADRs/0025-solver-state-is-the-solvers.md)).

## 4. Dependencies

1. **Pure Rust.** No dependency with a C, C++ or Fortran build; no linked
   solver or prover; no FFI outside `wasm-bindgen`'s. `deny.toml` is the
   enforcement: `cargo deny check` fails on a banned crate, on a licence
   outside the allow-list (Apache-2.0, MIT, BSD-2/3, ISC, Zlib, MPL-2.0,
   BSL-1.0, CC0-1.0, Unicode-3.0, Apache-2.0 WITH LLVM-exception), on a
   wildcard path dependency, on a yanked version, or on a source other than
   crates.io (ADR [0015](../ADRs/0015-dependency-policy.md)).
2. **No third-party binary is required to build or run the product.**
   Reference solvers (Z3, CaDiCaL, Kissat, CVC5, Apalache) are read as
   specifications and as sources of ported algorithms; their copyrights
   stay in `THIRD_PARTY_NOTICES.md`.
3. **A dependency is added with a reason** in the manifest comment: what it
   replaces, why a workspace crate cannot, and what it costs in build time
   and in the wasm bundle.
4. **A dependency has a reference.** `just doc-gate` refuses a workspace
   edge no production file of the dependent names (the architecture page's
   generator counts them: a bench target and an example count, a test
   module does not), and `cargo machete` in `just lint` refuses a
   third-party dependency no source of the member names. The one exception
   is a dependency that exists for feature unification and is named by
   nothing; its manifest carries the reason in a comment and the name in
   `[package.metadata.cargo-machete]`'s ignore list. A `[workspace.dependencies]`
   entry is inherited by a member, or removed (ADR
   [0022](../ADRs/0022-dependencies-have-references.md)).
5. **Features change the set of compiled dependencies, nothing else**
   ([`architecture.md`](architecture.md) §4.8), and a feature that gates
   no code and selects no dependency is deleted, not reserved (ADR
   [0022](../ADRs/0022-dependencies-have-references.md)).
6. **Duplicate versions warn**; a second major version of a crate the
   workspace already depends on is a decision.
7. The SciRS2-specific prohibitions of the upstream ecosystem (no `rand`,
   no `ndarray`) are not rules of this fork: the crates that need a random
   source depend on `rand`, and every random source that feeds a verdict
   is seeded deterministically.

## 5. Generated pages and gates

| Page | Generator | Gate | Lives in |
|---|---|---|---|
| the crate section of `spec/system/architecture.md` | `scripts/gen_architecture_deps.py` | `just doc-gate` | `spec/` |
| the environment registry | `scripts/gen_environment_doc.py` | `just env-gate` | `agent/memory/guides/environment.md` |

A generated section is changed through its script; a generator writes only
what the manifests or the call sites can prove, and never the tree's state.

## 6. Typographic and prose conventions

1. **En dashes (`–`), never em dashes**, in every tracked text file;
   `just fmt` rewrites the ones that slip in.
2. **Comment banners** are `// ======== name ========` on one line; `just
   fmt` normalises the others.
3. **Code identifiers** in prose are in backticks and qualified with their
   crate when the page spans crates (`nixie_solver::Solver::check`).
4. **Prose in code** states the invariant or the reason, not the history:
   a comment explains why the code is as it is, and names the rule's page
   or the ADR when one exists; issue numbers and dates belong in the
   commit message, not the comment.
5. **Commit messages** name the change and its evidence, with the prefix
   of its kind (`spec:` for a specification change, `arch:` for a
   structural one, `fix:` for a defect, `docs:` for documentation,
   `bench:` for a harness); a landing says which gates it cleared.

## 7. Landing

1. Finished work lands on `main` as complete steps – the code and its
   tests, or a study with its recorded verdict; nothing lands half-done to
   be finished later.
2. Only the files a step owns are staged; a worktree's uncommitted work on
   another step is never swept into a commit.
3. Worktrees, branches and artifacts created for a step are removed when it
   lands; a precompiled binary of a landed commit may be kept under the
   gitignored `precompile/` as a measurement baseline. The shared build
   pool is none of a step's artifacts (§1.8): a removed checkout's units
   age out of it, and only `just cargo-slots-gc` collects it.
4. The verification bar is [`verification.md`](verification.md) §1; the
   landing gate for a solving change is [`measurement.md`](measurement.md)
   §2.

## 8. The documentation

1. **Two halves.** `spec/` is normative and states requirements;
   `agent/memory/` records transient state – guides to the tree as it is,
   handoffs between sessions, studies with their measurements. The rules
   for each half are in [`../README.md`](../README.md) and
   [`../../agent/README.md`](../../agent/README.md) (ADR
   [0014](../ADRs/0014-documentation-split.md)).
2. **A README beside the thing it describes** – a crate, a sub-package, a
   harness – states the thing's role, how it is built and run, and points
   to its specification and its guide. It carries no status: no test
   counts, no parity numbers, no "last updated".
3. **Rustdoc** is the code's documentation: a doc comment states the
   contract of its item and keeps its examples compiling (a doc-test); a
   module's doc states its invariants. A reference in a doc comment to a
   page names the page's path under `spec/` or `agent/memory/`.
4. **A code comment cites the decision or the page for the reason, and a
   study or a handoff for the measurement alone.** A heuristic's
   justification is the decision record or the system page that states it;
   the dated note under `agent/memory/` is where its numbers live. The
   notes production code cites are counted by `scripts/citations.py`
   (`just cite-gate`), and the number may only fall: a note's conclusion
   moves into the record or page it supports, and the comment cites that
   (ADR [0014](../ADRs/0014-documentation-split.md)).
