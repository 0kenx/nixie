# Overflow checks in `release`: what they cost and what the tree does with them

> **Study** – dated 2026-12-20; issue #252.  `main` at `d09e5547` is the
> base.  `[profile.release]` had no `overflow-checks`: rustc checks integer
> overflow in a debug build and in no optimized one unless told to, and the
> one time it mattered the wrap was the shape of a wrong answer
> (`2026-09-13-lia-wide-literal-arithmetic.md`: `i64::MAX + 1` in the
> linear parser's accumulator, a panic in debug, a different coefficient in
> `release`).  Decision: ADR 0032.

## Question

What does the check cost an optimized build, and is that a price every
optimized build can pay – the competition binaries included?

## Method

- **Two builds** of the `nixie` binary from one tree: `off` is `main`'s
  `release`; `on` adds `overflow-checks = true` to it.  Nothing else
  differs.
- **The perf gate** (`bench/perf_gate/run_gate.sh`), `off` the baseline and
  `on` the candidate: the twelve cells, a 150 s cap, deterministic counters.
  The box carried other work (load 25–40 on 20 cores): the counters do not
  feel it, the wall does.
- **Paired instructions**
  (`bench/perf_gate/paired_instructions.sh`): `perf stat` on the same
  cells, both arms, the deterministic cost the gate is blind to.
- **The addition of 2026-09-13**, unchecked on purpose in a throwaway test
  of `nixie-time` (a crate with no dependency), built once under each
  profile.
- **The wasm package**: `cargo rustc --profile release --target
  wasm32-unknown-unknown -p nixie-wasm -v -- --print cfg`, with the
  `nlsat` feature and without it, reading the `rustc` command cargo prints
  for the crate.  `rustc`'s own `cfg` does not say: `overflow_checks` is
  listed by a nightly compiler alone.
- **The tree under the check**, in `release`: the reproducer's pins
  (`nixie-solver/tests/arith_wide_literal_regressions.rs`), the Z3 parity
  suite (177 cells), and the 99 small `satcomp2025` CNFs through
  `nixie --dimacs` under a 60 s cap, each watched for an abort.

## Numbers

**Search is not moved.**  Perf gate, `off` → `on`: conflicts geomean
1.000, decisions 1.000, over the nine decided cells, every conflict count
bit-identical; wall 1.08 (the cells 0.92–1.31, the machine's noise); the
three cells both arms decide in preprocessing are trivial.  PASS.

**Instructions are.**  Paired instruction counts, `on` / `off`:

| Cell | Ratio | Conflicts (`off` → `on`) |
|---|---:|---|
| `Carry_Bits_Fast_19` | 1.0558 | 5,827 → 5,827 |
| `s38584` | 1.0444 | 18,797 → 18,797 |
| `b21` | 1.0748 | 168,693 → 168,693 |
| `SCPC-500-13` | 1.0996 | 233,476 → 233,476 |
| `x9-07092.sat` | 1.1032 | 37,921 → 37,921 |
| `circuit_48in64out_…dist128_seed3` | 1.0693 | 127,316 → 127,316 |
| `frb35-17-5_ext` | 1.0848 | 315,771 → 315,771 |
| `WS_500_16_90_70` | 1.0941 | 2,242,490 → 2,242,490 |
| `6s299b685_Iter22` | 1.0260 | 2,016 → 2,016 |
| `GP_105_308_40` | 1.1320 | 0 → 0 |
| `hwmcc17miters-xits-iso-6s163` | 1.4578 | 0 → 0 |
| `hwmcc17miters-xits-iso-6s299b685` | 1.4466 | 0 → 0 |
| **geomean, 12 cells** | **1.1329** | |

Four to thirteen per cent on the cells the search decides; forty-five on
the two that preprocessing decides outright, where the fixed-width integer
arithmetic of the clause database and the bit-vector blast is most of the
run.  The binary grows by 1.0 % (20,370,408 → 20,575,976 bytes).

**The addition, under each profile.**  `release`: `panicked at
zz_overflow_probe.rs:11:15: attempt to add with overflow`.  `competition`
(`inherits = "release"`, `overflow-checks = false`): the test passes –
the sum is `i64::MIN`, and nothing says so.

**The wasm package.**  `rustc` is told `opt-level=3 panic=abort
overflow-checks=on` for `nixie_wasm` itself, in the build with `nlsat` and
in the build without it.  In the full build 81 of the 98 invocations carry
the flag; the other 8 are build scripts and proc-macro crates compiled for
the host, under cargo's build-override, which takes no setting from
`release`: build-time tools, not the package.

**The tree under the check.**  Nothing aborts:

| Run, `release` with the check | Cells | Result |
|---|---:|---|
| the reproducer's pins, `nixie-solver`'s `arith_wide_literal_regressions` | 57 | 57 passed, none failed |
| the Z3 parity suite (`bench/z3_parity`, built with `release`) | 177 | 176 correct, 0 wrong, 1 inconclusive (z3 `unknown` on an AUFLIA cell), 0 errors |
| the 99 small `satcomp2025` CNFs, `nixie --dimacs`, 60 s cap | 99 | 15 `sat`, 10 `unsat`, 74 beyond the cap |

The pins are the sites the 2026-09-13 sweep found by hand; with the check in
the optimized build they are checked where they run, not only where they
were hunted.

## Verdict

- `release` carries the check and so does every profile that inherits it:
  the wall stays inside the gate's band, the counters do not move, and an
  unchecked overflow is an abort naming its site instead of a coefficient
  nobody asked for.  The library, the `nixie` binary, the servers, the wasm
  package and the benchmarks are built with it.
- The competition binaries opt out by name.  Thirteen per cent of the
  instructions is not theirs to pay: `competition` is `release` without the
  check, for `scripts/package_smtcomp.sh` and the `nixie-smtcomp` image,
  and for nothing that ships to a user.
- `just overflow-gate` reads the setting from the `rustc` invocation cargo
  makes, for `release`, `server`, `bench`, `perf` and `competition`, in
  three seconds; on `main`'s manifest it is red for the four that ship.
- A cost recorded before this day is not one recorded after: same
  trajectory, thirteen per cent more instructions.  The gate's pinned
  baseline (`750bab4b`) predates the check and carries it in every wall
  ratio until it is re-pinned; the benchmarking guide says so.
- `nixie-nostd-smoke` catches the panic of an overflowing addition where a
  panic unwinds (the debug build `just verify` runs it in) and states the
  rule; the README's build section says what a host's profile must carry.

## Not this study's

Where the 2026-09-13 debug-binary sweep stands today is issue #251's: a
sweep that ran once, by hand, and no run that compares what the two builds
answer.
