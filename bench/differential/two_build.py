#!/usr/bin/env python3
"""The two-build differential – `spec/system/verification.md` §6.4.

A check that is compiled out of a release build is a verdict that differs
between the debug and the release binary whenever it fires.  This harness
runs every instance of the parity corpus and of the soundness pins through
both binaries and is red on any verdict that differs, on a debug binary
that panics, and on one build deciding where the other answers `unknown`.

    bench/differential/two_build.py                 # the run
    bench/differential/two_build.py --self-test     # the comparator's controls
    bench/differential/two_build.py --control       # a planted debug-only verdict change must go red

A timeout under the harness's cap is no verdict: it is counted and listed,
and says nothing about the builds.  `--self-test` plants pairs of outcomes
before the comparator; `--control` plants the fault end to end, with two
shell scripts standing in for the binaries and answering differently from
each other, and fails unless the harness goes red on them.
"""

from __future__ import annotations

import argparse
import lzma
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
CAP_SECONDS = 60  # the default; `--cap SECONDS` raises it on a loaded box
VERDICT = re.compile(rb"^(sat|unsat|unknown)\s*$", re.M)


def binaries(dev: str | None, release: str | None) -> tuple[pathlib.Path, pathlib.Path]:
    """The two binaries: cargo's target directory (`CARGO_TARGET_DIR`, else
    `target/`) and its `debug` and `release` profiles."""
    import os

    target_dir = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    return pathlib.Path(dev or target_dir / "debug" / "nixie"), pathlib.Path(release or target_dir / "release" / "nixie")


def instances() -> list[tuple[pathlib.Path, bool]]:
    """`(path, is_cnf)` for the parity corpus and the soundness pins."""
    found: list[tuple[pathlib.Path, bool]] = []
    for path in sorted((ROOT / "bench" / "z3_parity" / "benchmarks").rglob("*.smt2")):
        found.append((path, False))
    for crate in sorted(ROOT.glob("nixie-*")):
        fixtures = crate / "tests" / "fixtures"
        if not fixtures.is_dir():
            continue
        for path in sorted(fixtures.rglob("*")):
            if path.suffix == ".smt2":
                found.append((path, False))
            elif path.name.endswith(".cnf") or path.name.endswith(".cnf.xz"):
                found.append((path, True))
    return found


def run(binary: pathlib.Path, path: pathlib.Path, is_cnf: bool, cap: int = CAP_SECONDS) -> str:
    command = [str(binary)] + (["--dimacs", str(path)] if is_cnf else [str(path)])
    try:
        done = subprocess.run(command, capture_output=True, timeout=cap)
    except subprocess.TimeoutExpired:
        return "timeout"
    verdict = VERDICT.findall(done.stdout)
    if verdict:
        return verdict[-1].decode()
    return "crash" if done.returncode != 0 else "no-verdict"


def compare(debug: str, release: str) -> tuple[str, str]:
    """`(colour, why)` for one instance: `red`, `amber` or `green`."""
    if debug == release:
        return "green", ""
    if "timeout" in (debug, release) or "no-verdict" in (debug, release):
        return "amber", f"debug {debug}, release {release}"
    return "red", f"debug {debug}, release {release}"


def differential(dev: pathlib.Path, release: pathlib.Path, quiet: bool = False, cap: int = CAP_SECONDS) -> tuple[int, int, int, list[str]]:
    red = amber = green = 0
    lines: list[str] = []
    with tempfile.TemporaryDirectory(prefix="nixie-two-build-") as scratch:
        for path, is_cnf in instances():
            fed = path
            if path.name.endswith(".xz"):
                fed = pathlib.Path(scratch) / path.name[:-3]
                fed.write_bytes(lzma.decompress(path.read_bytes()))
            outcome = compare(run(dev, fed, is_cnf, cap), run(release, fed, is_cnf, cap))
            colour, why = outcome
            red += colour == "red"
            amber += colour == "amber"
            green += colour == "green"
            if colour != "green":
                lines.append(f"{colour}: {path.relative_to(ROOT)}: {why}")
            elif not quiet:
                lines.append(f"green: {path.relative_to(ROOT)}")
    return red, amber, green, lines


def self_test() -> int:
    """The comparator's controls: what must be red, what amber, what green."""
    cases = [
        (("sat", "sat"), "green"),
        (("unsat", "unsat"), "green"),
        (("unknown", "unknown"), "green"),
        (("unsat", "sat"), "red"),
        (("sat", "unsat"), "red"),
        (("crash", "sat"), "red"),
        (("sat", "unknown"), "red"),
        (("unknown", "unsat"), "red"),
        (("timeout", "sat"), "amber"),
        (("sat", "timeout"), "amber"),
    ]
    failed = 0
    for (debug, release), expected in cases:
        colour, _ = compare(debug, release)
        if colour != expected:
            failed += 1
            print(f"self-test: debug {debug}, release {release}: {colour}, expected {expected}", file=sys.stderr)
    print(f"two-build self-test: {len(cases) - failed} of {len(cases)} comparator cases as expected")
    return 1 if failed else 0


def control() -> int:
    """A planted debug-only verdict change, end to end: two stand-in binaries
    answer differently from each other on every instance, and the whole
    harness – discovery, decompression, invocation, parsing, comparison –
    must go red on every one of them."""
    with tempfile.TemporaryDirectory(prefix="nixie-two-build-control-") as scratch:
        scratch = pathlib.Path(scratch)
        # The stand-ins answer `unsat` (dev) or `sat` (release) for any
        # instance file they are given, whatever its format.
        for name, answer in (("dev", "unsat"), ("release", "sat")):
            script = scratch / name
            script.write_text(
                "#!/bin/sh\nfor f in \"$@\"; do case \"$f\" in -*) ;; *) echo " + answer + ";; esac; done\n"
            )
            script.chmod(0o755)
        before = len(instances())
        red, amber, green, _ = differential(scratch / "dev", scratch / "release", quiet=True)
        if before == 0:
            print("control: no instance found to plant on", file=sys.stderr)
            return 1
        if red != before or amber or green:
            print(
                f"control: the harness did not go red on every planted instance: "
                f"{red} red, {amber} amber, {green} green of {before}",
                file=sys.stderr,
            )
            return 1
        print(f"two-build control: a planted debug-only verdict change went red on all {before} instances")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dev", help="the debug binary (default: <target>/debug/nixie)")
    parser.add_argument("--release", help="the release binary (default: <target>/release/nixie)")
    parser.add_argument("--quiet", action="store_true", help="list the instances that are not green only")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--cap", type=int, default=CAP_SECONDS, help=f"seconds per run (default {CAP_SECONDS})")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.control:
        return control()
    dev, release = binaries(args.dev, args.release)
    for binary in (dev, release):
        if not binary.is_file():
            print(f"error: {binary} is not built – build both profiles first", file=sys.stderr)
            return 2
    red, amber, green, lines = differential(dev, release, args.quiet, args.cap)
    for line in lines:
        print(line)
    print(f"two-build differential: {green} green, {amber} amber (a timeout, no verdict), {red} red")
    return 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
