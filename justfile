default:
    @just --list

_fuzz_dir := "fuzz"
_fuzz_targets := "fuzz_smtlib_parser fuzz_term_builder fuzz_solver fuzz_theory_arithmetic fuzz_theory_bitvector fuzz_theory_array fuzz_quantifiers fuzz_tactics fuzz_parse_and_solve"

# Every recipe selects the SAME package set and features (`--workspace
# --all-features`). Cargo resolves features per invocation, and a different
# selection (`cargo build` vs `cargo build -p x`, with or without
# `--all-features`) resolves a different feature set for the shared crates –
# so it compiles and keeps a second copy of them, and every later edit to
# nixie-core & co. is compiled once per selection you alternate between.
# Use `just t <pkg> [filter]` for a quick single-crate test run.

# ======== Build ========

build:
    cargo build --workspace --all-features

build-release:
    cargo build --workspace --release --all-features

# ======== Shared build slots ========
#
# In the dev shell `cargo` is scripts/cargo-slot/cargo. A build, a check, a
# clippy run or a doc build leases one of two shared build dirs
# (`NIXIE_CARGO_SLOTS`), compiles there and links its final artifacts into
# ./target, so the checkouts of this repository share what they compile
# instead of each keeping a target dir of its own (ADR 0033).
#
# `cargo-slot: waiting for a build slot (queue position N)` means wait. Exit
# 75 is a queue state, not a failure: at most two builds queue per checkout,
# and a new submission is refused when the queue is long. Weigh whether the
# build is needed and retry later; never take a build out of the pool
# (CARGO_TARGET_DIR, CARGO_BUILD_BUILD_DIR, --target-dir) to dodge the wait.
# Tests run from a nextest archive (just test, just t), which releases its
# slot before the tests run; a bare `cargo test` is refused.

# Show who holds each shared cargo build slot, for how long, and the queue.
cargo-slots *args='':
    ./scripts/cargo-slot/cargo-slot-status {{ args }}

# Cancel a slot holder or queue ticket shown by cargo-slots. Local developer
# tooling for the shared pool, never a deployment or authorization gate.
[positional-arguments]
cargo-slots-evict *args:
    python3 scripts/cargo-slot/evict.py "$@"

# Atomically relocate an existing pool on Linux. All checkouts keep the same leases.
cargo-slots-migrate:
    python3 scripts/cargo-slot/location.py --migrate

# Preview busy slots live. Pass --apply to collect ahead of queued builds.
cargo-slots-gc *args='':
    python3 scripts/cargo-slot/collect.py gc {{ args }}

# Exclude one slot from Cargo GC until re-enabled.
[positional-arguments]
slots-gc-disable target number:
    python3 scripts/cargo-slot/control.py disable "$@"

# Allow Cargo GC in one slot again.
[positional-arguments]
slots-gc-enable target number:
    python3 scripts/cargo-slot/control.py enable "$@"

# Move a build to the front by its displayed queue position.
[positional-arguments]
slot action position:
    python3 scripts/cargo-slot/control.py "$@"

# Exercise queue limits, history and emergency preemption in a disposable pool.
check-cargo-slot-scheduling:
    python3 scripts/cargo-slot/check-scheduling

# Disk use: ignored artifacts in the checkout and the shared build slots.
disk:
    #!/usr/bin/env bash
    set -euo pipefail
    echo "== ignored artifacts in the checkout (largest first) =="
    git status --ignored --porcelain=v1 | awk '$1 == "!!" { $1 = ""; sub(/^ /, ""); print }' |
        { grep -v -e '/target/' -e '^\.git/' || true; } |
        while IFS= read -r path; do du -sh -- "$path" 2>/dev/null; done | sort -rh | head -25
    echo "== shared cargo build slots (never delete .git/cargo-slots; see just cargo-slots-gc) =="
    du -sh -- "$(git rev-parse --git-common-dir)"/cargo-slots/* 2>/dev/null || echo "(none)"
    echo "== filesystem =="
    df -h -- .

# The `nixie-tla` a release serves: statically linked against musl by the
# flake's `packages.nixie-tla`, so it runs on any Linux outside any shell,
# packed under `target/release-tla/` as `nixie-tla-<version>-x86_64-unknown-linux-musl.tar.gz`
# with a sha256 beside it. `gh release upload <tag> <file>` from there. A
# project that holds its machines to a model's state graph dumps it with this
# binary and pins the build by `nixie-tla --version`.
tla-release:
    #!/usr/bin/env bash
    set -euo pipefail
    out="$PWD/target/release-tla"
    rm -rf "$out"
    mkdir -p "$out"
    nix build .#nixie-tla -o "$out/result"
    version="$("$out/result/bin/nixie-tla" --version | awk '{print $2}')"
    name="nixie-tla-$version-x86_64-unknown-linux-musl"
    mkdir -p "$out/$name"
    cp "$out/result/bin/nixie-tla" "$out/$name/"
    cp README.md LICENSE THIRD_PARTY_NOTICES.md "$out/$name/"
    tar -C "$out" -czf "$out/$name.tar.gz" "$name"
    (cd "$out" && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
    echo "$out/$name.tar.gz"

watch:
    cargo watch -x 'build --workspace --all-features'

# ======== Test ========

# Tests run from a nextest archive (scripts/cargo-slot/test-archive): the build
# leases a shared build slot and releases it before the tests run, and the
# binaries are the archive's own copy, which no later build of this checkout
# replaces under a running test. The dev shell's cargo shim refuses `cargo
# test` and a bare `cargo nextest run` (ADR 0033).

# `--lib --bins --tests` skips the ~50 examples: nextest runs no tests from
# them, yet building them was ~1/4 of a test rebuild's compile+link time.
# `just lint` (clippy --all-targets) still compiles every example.
#
# Run every test in the workspace.
test:
    ./scripts/cargo-slot/test-archive --workspace --all-features --lib --bins --tests --

# Same `--workspace --all-features` selection as `just test`, so it reuses
# those artifacts instead of resolving (and compiling) a second feature set
# of nixie-core & co. the way a `-p <pkg>` build does.
#
# One crate's tests: `just t nixie-sat` or `just t nixie-sat 'test(/^kitten::/)'`.
t pkg filter="all()":
    ./scripts/cargo-slot/test-archive --workspace --all-features --lib --bins --tests -- -E 'package({{pkg}}) & ({{filter}})'

# A doc test is compiled by rustdoc as it runs, so no archive can carry it:
# this build leases a slot and holds it for the whole run.
test-doc:
    cargo test --doc --workspace --all-features

test-all:
    just test
    just test-doc

# ======== Lint / Format / Audit ========

# `--force-warn clippy::expect_used --force-warn clippy::panic`: the two stay
# warnings in the gate (visible on every run, never silent) even after
# `-D warnings`, as the workspace lint table says; everything else that warns
# is an error. `--force-warn` is what makes a lint immune to the blanket deny.
lint:
    cargo clippy --workspace --all-features --all-targets -- -D warnings --force-warn clippy::expect_used --force-warn clippy::panic
    # A dependency no source of its member names is deleted, not kept: a
    # workspace edge is refused by `just doc-gate` (the architecture page's
    # generator counts the references), a third-party one here. A dependency
    # that exists for feature unification and is named by nothing is an
    # exception the manifest states twice: a comment with the reason, and
    # the `[package.metadata.cargo-machete]` ignore list (ADR 0015 §3).
    cargo machete
    cargo deny check bans
    just clock-gate
    just env-gate
    just doc-gate
    just manifest-gate
    just unsafe-gate
    just overflow-gate
    just ledger-gate
    just debug-only-gate
    just state-gate
    just cite-gate
    just config-gate
    just fields-gate
    just dead-state-gate
    just audit-pub

# The clock is read through `nixie-time` (issue #54): `std::time::Instant::now`
# aborts on wasm32-unknown-unknown, where `nixie-time`'s stand-ins freeze
# instead. `clippy::disallowed_methods` cannot enforce it (on native targets
# the stand-ins ARE the std types, so the lint flags them too – see
# clippy.toml), so the gate is a path grep over every crate that is compiled
# into the wasm build or is a library crate's own test or example, plus the
# two tooling crates that hold themselves to the same rule. A bare
# `Instant::now()` is covered because every `Instant`/`SystemTime` in these
# crates is imported from `nixie_time` or named in full – a `use std::time::`
# that names either is what this catches. The binaries, bench harnesses and
# fuzz targets never run on wasm and may use `std::time`.
clock-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    pattern='std::time::(Instant|SystemTime|UNIX_EPOCH)\b|use std::time::\{[^}]*\b(Instant|SystemTime|UNIX_EPOCH)\b'
    crates="nixie-base nixie-core nixie-math nixie-sat nixie-nlsat nixie-theories nixie-solver nixie-proof nixie-spacer nixie-opt nixie-tla-explicit nixie-tla-check nixie-smtcomp"
    if rg -n "$pattern" $crates --glob '*.rs'; then
        echo "error: a clock read bypasses nixie-time: \`std::time::Instant\`/\`SystemTime\` abort on wasm32-unknown-unknown – use \`nixie_time::Instant\`/\`SystemTime\` (issue #54)" >&2
        exit 1
    fi
    echo "clock-gate: every clock read in $crates goes through nixie-time"

fmt:
    #!/usr/bin/env bash
    set -euo pipefail
    RUSTC_WRAPPER= cargo fmt --all
    just emrep
    just comment-clean

fmt-check:
    cargo fmt --all -- --check

# Replace em dashes with en dashes in tracked files.
emrep:
    @emrep --dashes-only

# Report tracked files with em dashes without rewriting them.
emrep-check:
    @emrep --dashes-only --check

comment-clean:
    #!/usr/bin/env bash
    set -euo pipefail
    mapfile -d '' -t files < <(
        git ls-files -z -- '*.rs' \
            | xargs -0 -r rg -l -0 '^\s*//\s*(?:=+\s*$|[-=─]{2,}.*[-=─]{2,}\s*$)' -- || true
    )
    ((${#files[@]})) && perl -0pi -e 's{^(\s*// )=+\h*\n\1([^\n]+?)\h*\n\1=+\h*$}{$1."======== ".$2." ========"}gme; s{^(\s*// )[-=─]{2,}\h*(.*?)\h*[-=─]{2,}\h*$}{$1."======== ".$2." ========"}gme' "${files[@]}"

audit:
    cargo deny check

# Unreachable public API (issue #58): `dead_code` cannot see a `pub` item
# reachable from a crate root, so an exported item nothing in the workspace
# names is invisible to every other gate. `scripts/unreachable_pub.py` is a
# name scan (unrestricted `pub`, 8+ characters, not named by any other
# member's sources, tests, examples or benches, or by the fuzz targets): a
# report, and a ratchet – the count may fall freely and may not rise above
# the ceiling recorded here. A `pub(crate)` or `pub(super)` item is not
# public and is not counted; `dead_code` audits it. A `pub mod` no other
# member names is the second line of the report and has its own ceiling
# (ADR 0023): a module no product reaches is deleted with its tests, and
# the number can only go down. A type that is only ever the type of a
# public field of a struct or enum another crate names is reached with it
# (`SatKnobs::factor_sched: FreshSchedule`), counted on the report's third
# line and not as unreachable: 43 the name scan had counted, and the
# ceiling tightened from 1200 to 1158 with them (2026-12-23).
audit-pub:
    #!/usr/bin/env bash
    # `-e`: a count above the ceiling fails the recipe. Until issue #129 the
    # line ran without it, so the error went to stderr and the `echo` below
    # set the exit status to 0 – the count rose 5 012 to 5 054 above the
    # ceiling and the gate said it passed.
    set -euo pipefail
    python3 scripts/unreachable_pub.py --crates
    python3 scripts/unreachable_pub.py --fail-over 1158 --fail-over-mods 14 > /dev/null
    echo "unreachable public API: at or below 1158 items and 14 modules (ratchet)"

# ======== Docs / Verify ========

doc:
    cargo doc --workspace --no-deps --all-features

verify:
    cargo build --workspace --all-features
    cargo clippy --workspace --all-features --all-targets -- -D warnings --force-warn clippy::expect_used --force-warn clippy::panic
    # Dead code is a warning in every member (`[workspace.lints.rust]`, inherited
    # by all), so the clippy line above already fails on it; this is the same
    # gate said plainly, at the rustc level (issue #58).
    RUSTFLAGS="-W dead_code -W unused_variables -W unused_imports -W unused_mut -W unreachable_code" cargo check --workspace --all-features --all-targets
    cargo fmt --all -- --check
    cargo doc --workspace --no-deps --all-features
    just clock-gate
    just env-gate
    just doc-gate
    just manifest-gate
    just unsafe-gate
    just overflow-gate
    just ledger-gate
    just debug-only-gate
    just recursion-gate
    just state-gate
    just cite-gate
    just config-gate
    just fields-gate
    just dead-state-gate
    just audit-pub
    # The `no_std` configuration: the library crates built without their
    # `std` feature (`--no-default-features`), warnings denied, then run.
    # `-p nixie` is the root of the no_std dependency graph; `-p
    # nixie-nostd-smoke` is a binary whose graph turns no library's `std`
    # feature on, so the solver it runs is the one compiled without `std`
    # (issue #53: 599 cfg sites had never been built by any command).
    RUSTFLAGS="-Dwarnings" cargo check -p nixie --no-default-features
    cargo run -p nixie-nostd-smoke
    # The shipped wasm configuration (scripts/wasm_build.sh) builds for
    # wasm32-unknown-unknown with `std`: the one target on the frozen
    # nixie-time clock. Both builds, with the crate's one feature (`nlsat`,
    # the default) and without it (`--no-default-features`, the `minimal`
    # profile the script ships); the target is pinned in rust-toolchain.toml.
    cargo check -p nixie-wasm --target wasm32-unknown-unknown
    cargo check -p nixie-wasm --target wasm32-unknown-unknown --no-default-features
    # Every member on its own (`-p`): the one recipe that resolves each
    # package alone, so it runs after everything that shares artifacts.
    just member-check

verify-full:
    just verify
    just test-all

# ======== Fuzz ========

# cargo-fuzz builds the target and then runs it through `cargo run`, which
# in the dev shell's cargo shim would lease a shared build slot for the whole
# run. The fuzz workspace is its own and builds on a nightly toolchain, so it
# builds outside the pool (ADR 0033): a named target directory is the shim's
# opt-out, and `fuzz/target` is where cargo-fuzz finds the binary anyway.
fuzz-run target duration="60":
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ -n "${NIXIE_FUZZ_TOOLCHAIN_BIN:-}" ]]; then
      export PATH="${NIXIE_FUZZ_TOOLCHAIN_BIN}:$PATH"
    fi
    if ! rustc -Z help >/dev/null 2>&1; then
      echo "cargo-fuzz requires a nightly rustc; enter the Nix dev shell or set NIXIE_FUZZ_TOOLCHAIN_BIN to a nightly toolchain bin directory." >&2
      exit 1
    fi
    export CARGO_TARGET_DIR="$PWD/{{_fuzz_dir}}/target"
    corpus_dir="{{_fuzz_dir}}/corpus/{{target}}"
    mkdir -p "$corpus_dir"
    cargo fuzz run --fuzz-dir {{_fuzz_dir}} {{target}} "$corpus_dir" -- -timeout=5 -max_total_time={{duration}}

fuzz-smoke:
    #!/usr/bin/env bash
    set -euo pipefail
    for t in {{_fuzz_targets}}; do just fuzz-run "$t" 15; done

fuzz-nightly:
    #!/usr/bin/env bash
    set -euo pipefail
    for t in {{_fuzz_targets}}; do just fuzz-run "$t" 300; done

fuzz-list:
    @echo "Available fuzz targets: {{_fuzz_targets}}"

# The library crates read the environment in one place (issue #55): the
# process-start snapshot in nixie-base's `env` module (`env::get`, `get_os`,
# `is_set`). A raw read anywhere else – `std::env::var`, `var_os`, `getenv`
# – bypasses the snapshot and brings back the per-call-site `getenv` cost
# the snapshot removed (measured at two thirds of a run's cycles when the
# probes were raw). `agent/memory/guides/environment.md` lists every variable
# and is
# generated from those call sites, so it must be current.
env-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    pattern='\b(std::env::var|env::var_os|nixie_core::env::var|getenv)\('
    # Test code may read the environment for its own purposes (a child
    # process recognising itself); the library may not.
    if rg -n "$pattern" nixie-base/src nixie-core/src nixie-math/src nixie-sat/src nixie-theories/src nixie-solver/src \
        --glob '*.rs' --glob '!nixie-base/src/lib.rs' --glob '!**/tests.rs' --glob '!**/tests/**'; then
        echo "error: an environment read outside nixie-base's \`env\` snapshot (issue #55) – use \`crate::env::get\`/\`get_os\`/\`is_set\`" >&2
        exit 1
    fi
    python3 scripts/gen_environment_doc.py --check

# Every member inherits `rust-version`, `version` and `edition` from
# `[workspace.package]` (spec/system/engineering.md §1.5): cargo checks the
# MSRV against the toolchain and publishes it per package, so a floor stated
# on a quarter of the crates is a flag, not a floor – the let-chain floor the
# root manifest gives the evidence for is enforced where it matters, on every
# crate. A version or an edition written by hand in a member is the same
# drift one bump later.
# The `unsafe` policy is "deny at the root, opt out with a reason" (ADR
# 0024): a library crate carries `#![deny(unsafe_code)]` or
# `#![forbid(unsafe_code)]`, and a file that needs an `unsafe` block opts
# out with `#[allow(unsafe_code, reason = "…")]` and a safety comment on
# each block. The audit is `scripts/unsafe_optouts.py`: it fails on an
# opt-out that carries no reason and on an opt-out in a file outside the
# audited list it keeps, so the list only changes by a commit that changes
# it there (spec/system/engineering.md §3.6).
unsafe-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/unsafe_optouts.py

# An integer that overflows is a panic in every build, and the competition
# binaries alone opt out (ADR 0032, spec/system/engineering.md §1.4). The
# setting is read from the compiler invocation cargo makes, not from the
# manifest: a nightly `rustc` alone lists `overflow_checks` among its cfg,
# so `scripts/overflow_profiles.py` reads the `rustc` command `cargo rustc
# -v` prints for `nixie-time`, which has no dependency, once per profile.
overflow-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/overflow_profiles.py

# The soundness ledger names the tests that hold each invariant a verdict
# rests on (spec/system/soundness-ledger.md), and the record under
# agent/memory/ names the test that pins each wrong answer ever found.  A
# name is only worth what it points at: `scripts/soundness_ledger.py` fails
# on a row that names no test, on a name whose function is not in the tree,
# and on a record row whose study is missing.
ledger-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/soundness_ledger.py

# A `debug_assert!` compiles to nothing in an optimized build, and so does
# the code behind `#[cfg(debug_assertions)]`: in a debug build a false check
# is a loud panic, in a release one whatever it feared simply happens.  The
# rule (spec/system/verification.md §2.7): a check whose failure would be a
# wrong verdict is an `assert!`, and a `debug_assert!` stays only with a row
# in agent/memory/debug-only-ledger.md saying what the worst outcome in a
# release build is and what catches it.  The audit is
# `scripts/debug_only_places.py`: it fails on a place without a row, on a
# count that moved, on a stale row and on a row with no class.
debug-only-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/debug_only_places.py

# A walker that recurses on its input goes as deep as the input, and a stack
# that runs out ends the process – `abort`, not a panic, and never `unknown`.
# The rule (spec/system/verification.md §2.8): every recursion in a library
# crate is seen and has a line in scripts/recursion_allowed.txt saying what
# bounds its depth – it checks the stack budget, a cap bounds it, its depth
# is a logarithm of the size, or it is unchecked and tracked.  The audit is
# `scripts/recursion_audit.py`: it reads the MIR of the unoptimized build of
# every library crate (nothing is inlined away there), takes each crate's
# call graph and fails on a recursion without a line, on a stale line and on
# a `budget` line whose function calls no budget.  A cold target directory
# pays a check of every library crate; a warm one, under a minute.
recursion-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/recursion_audit.py

# Functional state is the solver's own (ADR 0025): no map, flag or cache a
# verdict depends on lives on the thread or in a static, where two solvers
# on one thread – a portfolio, a pool, a server's sessions – would share
# it. What may live there is stateless – a diagnostic counter, a
# recursion-depth guard, the memo of a pure function – and says so with a
# `// stateless:` reason on its declaration. The audit is
# `scripts/thread_state.py` (spec/system/solver.md §4.5).
state-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/thread_state.py

# A code comment cites the decision record or the specification page for the
# reason, and a study or a handoff for the measurement alone (ADR 0014). The
# dated notes production code cites are counted by `scripts/citations.py`
# and the number may only fall: 59 are cited today, each for a measurement
# whose conclusion is not yet in a record or a page – the backlog the census
# names, one note at a time (spec/system/engineering.md §8.4).
cite-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/citations.py --fail-over 59

# The typed configuration is the library's interface and the variables are
# the user's (ADR 0028): the one environment read at a solver's construction
# is `SolverConfig::from_env()`, and every other `env::get` below the
# configuration is a heuristic the typed interface does not expose yet. The
# counts per crate are a ratchet that may only fall, as knobs become fields
# (spec/system/configuration.md §4.7).
config-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/env_sites.py

# A continuation file's state is its own (ADR 0029): decision 0012 split the
# two large `impl Solver` blocks into child files, and each `Solver` stayed
# one flat struct that every child sees whole. The counts of fields and of
# `pub(super)` fields on the two structs – and, since #134, on the five theory
# god structs (`TheoryManager`, `EufSolver`, `BvSolver`, `Simplex`,
# `NlsatSolver`) – may only fall, as components with one owner leave them for
# a struct their file owns.
fields-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    python3 scripts/solver_fields.py --fail-over sat=29,solver=35,theory_manager=37,euf=38,bv=39,simplex=40,nlsat=38 --fail-over-super sat=29,solver=32,theory_manager=1,euf=0,bv=0,simplex=1,nlsat=38

# Fields that are written but never read (issue #134): `dead_code` counts
# `self.queue.clear()` and `self.counter += 1` as uses, so a vestige of a
# removed feature outlives every other gate. `scripts/dead_state.py` reports a
# field whose only accesses in its crate are `.clear()`, or – in a struct
# without a `Debug` derive – assignments; alias fields (`&`, `*`) are exempt.
# `-e` here, in `doc-gate` and in `member-check`: each names a check, then
# a closing `echo`; without it the check's failure went to stderr and the
# `echo` set the exit status to 0, so the recipe said it passed (the defect
# `audit-pub` carried until issue #129).
dead-state-gate:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 scripts/dead_state.py
    echo "dead state: no field is written but never read"

manifest-gate:
    #!/usr/bin/env bash
    set -uo pipefail
    for manifest in $(cargo metadata --format-version 1 --no-deps \
        | python3 -c 'import json, sys; print(" ".join(p["manifest_path"] for p in json.load(sys.stdin)["packages"]))'); do
        for key in rust-version version edition; do
            grep -q "^$key.workspace = true$" "$manifest" \
                || { echo "error: $manifest does not inherit $key from [workspace.package] (spec/system/engineering.md §1.5)" >&2; exit 1; }
        done
    done
    echo "manifest-gate: every member inherits rust-version, version and edition from [workspace.package]"

# `spec/system/architecture.md`'s crate section (count, roles, dependency edges,
# default build) is generated from `cargo metadata` (issue #68): the page
# cannot drift from the manifests.
doc-gate:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 scripts/gen_architecture_deps.py --check
    # A harness directory states its role, its entry point and the corpora it
    # needs in a README beside it (spec/system/tooling.md §3).
    for dir in bench/*/; do
        [[ -f "${dir}README.md" ]] || { echo "error: $dir has no README – state its role, its entry point and what it needs (spec/system/tooling.md §3)" >&2; exit 1; }
    done
    echo "doc-gate: every bench directory has a README"

# A package built with `-p` is resolved on its own (resolver 2): it gets only
# the features its own dependency declarations ask for, which the `--workspace
# --all-features` builds above never see – there every member's request is
# unified onto the same library crates. Decision 0009 made the TLA+ front
# end, the wasm cdylib and the bench harnesses "built on request", which is
# to say `-p`, and no gate resolved a member by itself: the
# heaplet crate did not compile alone (the workspace's `rustc-hash` is
# `default-features = false`, and nothing in its own graph turned `std` on
# for it), and a consumer that asked the solver for less than the shipped
# `std` + `nlsat` got a solver that answers `unknown` where the binaries
# `just build` makes solve. So: every member builds alone, and the solver
# each direct consumer resolves is read back from cargo (ADR 0020,
# spec/system/engineering.md §1.7). This is the one recipe that pays for a
# second compilation of the library crates per distinct feature set – the
# cost rule 1.3 of that page was written to avoid – so it runs last in
# `verify`, where its artifacts are reused by the next run.
member-check:
    #!/usr/bin/env bash
    set -euo pipefail
    python3 scripts/member_features.py
    for member in $(cargo metadata --format-version 1 --no-deps \
        | python3 -c 'import json, sys; print(" ".join(sorted(p["name"] for p in json.load(sys.stdin)["packages"])))'); do
        echo "member-check: cargo check -p $member"
        cargo check -p "$member" || exit 1
    done
    echo "member-check: every member builds alone"

# ======== Perf ========

flamegraph *args="":
    ./scripts/flamegraph.sh {{args}}

perf-check *args="":
    ./scripts/perf_check.sh {{args}}

perf-vs-z3 *args="":
    ./scripts/perf_vs_z3.sh {{args}}

# ======== Parity / Bindings / CLI ========

# Honest Z3 differential suite. Needs z3 4.15.4 on PATH. See bench/z3_parity/METHODOLOGY.md.
parity:
    ./bench/z3_parity/run_parity.sh

wasm profile="minimal":
    ./scripts/wasm_build.sh {{profile}}

cli *args="":
    cargo run --release -p nixie-cli -- {{args}}

# Removes this checkout's ./target. The shared build slots are not this
# checkout's to remove: `just cargo-slots-gc` previews what they hold and
# `just cargo-slots-gc --apply` collects what no build has used for a day.
clean:
    cargo clean
    rm -rf result
