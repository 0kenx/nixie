#!/usr/bin/env python3
"""The overflow gate – ADR 0032, `spec/system/engineering.md` §1.4.

An integer that overflows is a panic in every build that ships; the
competition binaries alone opt out.  The setting is read from the compiler
invocation cargo makes, never from the manifest: `cargo rustc -v` prints the
`rustc` command for a crate it compiles, and a trailing `--print cfg` makes
it compile `nixie-time` – which has no dependency – on every run, so the
command is there to read and no source is touched.

`rustc` checks overflow when it is told `-C overflow-checks=on`; told nothing
about overflow checks, it follows `-C debug-assertions`.  Its own `cfg` does
not say: `overflow_checks` is listed only by a nightly compiler.
"""

from __future__ import annotations

import re
import subprocess
import sys

CRATE = "nixie-time"
# The optimized profiles, and whether each checks integer overflow.
PROFILES: dict[str, bool] = {
    "release": True,
    "server": True,
    "bench": True,
    "perf": True,
    "competition": False,
}


def checks_overflow(profile: str) -> tuple[bool, str]:
    """Whether the `rustc` cargo runs for `CRATE` under `profile` checks
    integer overflow, and what was read."""
    run = subprocess.run(
        ["cargo", "rustc", "--profile", profile, "-p", CRATE, "-v", "--", "--print", "cfg"],
        capture_output=True,
        text=True,
        check=False,
    )
    if run.returncode != 0:
        return False, f"cargo could not build {CRATE} under it (exit {run.returncode})"
    command = re.search(r"Running `([^`]*)`", run.stdout + run.stderr)
    if command is None:
        return False, (
            f"cargo compiled nothing for {CRATE}, so the rustc command was not printed "
            "and the profile's flags cannot be read"
        )
    flags = command.group(1)
    explicit = re.search(r"-C\s?overflow-checks=(\w+)", flags)
    if explicit:
        return explicit.group(1) == "on", "overflow-checks=" + explicit.group(1)
    debug_assertions = re.search(r"-C\s?debug-assertions=(\w+)", flags)
    if debug_assertions:
        return (
            debug_assertions.group(1) == "on",
            "debug-assertions=" + debug_assertions.group(1),
        )
    return False, "neither flag: rustc's default"


def main() -> int:
    failures = []
    states = []
    for profile, must_check in PROFILES.items():
        state, read = checks_overflow(profile)
        states.append(f"{profile} {'checks' if state else 'does not check'}")
        if state != must_check:
            what = (
                "is built without overflow checks – a profile that ships carries them"
                if must_check
                else "carries overflow checks – it is the one opt-out"
            )
            failures.append(f"error: profile {profile} {what} (read: {read}; ADR 0032)")
    for failure in failures:
        print(failure, file=sys.stderr)
    if failures:
        return 1
    listed = ", ".join(states)
    print(f"overflow-gate: integer overflow: {listed} (ADR 0032)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
