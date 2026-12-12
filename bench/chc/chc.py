#!/usr/bin/env python3
"""The CHC-COMP corpus (issue #207): expected verdicts, solver runs, comparison.

    bench/chc/fetch.sh                                  # corpus into <repo>/chc-comp
    bench/chc/chc.py expected                           # rebuild bench/chc/expected.tsv
    bench/chc/chc.py run --solver nixie --bin target/release/nixie \\
        --track LIA-Lin --timeout 60 --jobs 8 --out /tmp/nixie-lia-lin.tsv
    bench/chc/chc.py run --solver eldarica --bin ../temp/eldarica/eld \\
        --track LIA-Lin --timeout 60 --jobs 8 --out /tmp/eld-lia-lin.tsv
    bench/chc/chc.py compare /tmp/nixie-lia-lin.tsv /tmp/eld-lia-lin.tsv

`expected.tsv` is read from the pinned checkout's `.yml` files: the
verdict CHC-COMP'26 records (`majority_vote_verdict`), how it was reached,
and what Spacer (z3) answered at the competition. A task with no
majority verdict has the `.yml` placeholder `true`, recorded here as `-`.

A `run` writes one line per task: track, task, verdict, seconds. A verdict
is `sat`, `unsat`, `unknown`, `timeout` or `error`. `compare` counts, per
track, the tasks solved and the answers that contradict the expected
verdict: a contradiction of a validated verdict is a soundness bug, one of
a majority vote is a lead to check by hand.
"""

import argparse
import concurrent.futures
import os
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CORPUS = ROOT / "chc-comp"
EXPECTED = HERE / "expected.tsv"
TRACKS = ("LIA-Lin", "LIA", "LRA-Lin")
VERDICTS = ("sat", "unsat", "unknown")


def read_yml(path):
    """The fields of a CHC-COMP task `.yml` this script needs.

    The files are machine-written in one shape (see the corpus README), so a
    line reader suffices and the script needs no YAML package.
    """
    fields = {"input": None, "majority": "-", "spacer": "-"}
    current = None
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if line.startswith("input_files:"):
            fields["input"] = line.split(":", 1)[1].strip()
        elif line.startswith("majority_vote_verdict:"):
            fields["majority"] = line.split(":", 1)[1].strip()
        elif line in ("sat:", "unsat:"):
            current = line[:-1]
        elif line.startswith("- ") and current is not None:
            if line[2:].strip() == "spacer":
                fields["spacer"] = current
        elif not line.startswith("- "):
            current = None
    return fields


def expected_verdict(majority):
    if majority.startswith("sat"):
        return "sat"
    if majority.startswith("unsat"):
        return "unsat"
    return "-"


def cmd_expected(args):
    corpus = pathlib.Path(args.corpus)
    rows = []
    for track in TRACKS:
        for entry in (corpus / f"{track}.set").read_text().split():
            yml = corpus / entry
            fields = read_yml(yml)
            task = (yml.parent / fields["input"]).relative_to(corpus)
            rows.append((track, str(task), expected_verdict(fields["majority"]),
                         fields["majority"], fields["spacer"]))
    with open(args.out, "w") as out:
        out.write("track\ttask\texpected\tbasis\tspacer_chccomp26\n")
        for row in rows:
            out.write("\t".join(row) + "\n")
    print(f"{len(rows)} tasks -> {args.out}")


def load_tsv(path):
    with open(path) as f:
        header = f.readline().rstrip("\n").split("\t")
        return [dict(zip(header, line.rstrip("\n").split("\t"))) for line in f if line.strip()]


def solver_command(solver, binary, timeout, task):
    if solver == "eldarica":
        return [binary, f"-t:{timeout}", str(task)]
    if solver == "z3":
        return [binary, f"-T:{timeout}", str(task)]
    return [binary, "--timeout", str(timeout), str(task)]


def run_one(solver, binary, timeout, corpus, track, task):
    start = time.monotonic()
    try:
        proc = subprocess.run(solver_command(solver, binary, timeout, corpus / task),
                              capture_output=True, text=True, timeout=timeout + 15)
        lines = [l.strip() for l in proc.stdout.splitlines()]
        verdict = next((l for l in lines if l in VERDICTS), None)
        if verdict is None:
            verdict = "timeout" if proc.returncode == 124 or "timeout" in proc.stdout else "error"
    except subprocess.TimeoutExpired:
        verdict = "timeout"
    elapsed = time.monotonic() - start
    # Eldarica, z3 and nixie's timeout supervisor all print `unknown` when
    # the limit cuts the run: an `unknown` at the limit is a timeout.
    if verdict == "unknown" and elapsed >= 0.98 * timeout:
        verdict = "timeout"
    return track, task, verdict, f"{elapsed:.2f}"


def cmd_run(args):
    corpus = pathlib.Path(args.corpus)
    tasks = [r for r in load_tsv(EXPECTED) if args.track in (None, r["track"])]
    if args.limit:
        tasks = tasks[: args.limit]
    done = 0
    with open(args.out, "w") as out, concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        out.write("track\ttask\tverdict\tseconds\n")
        futures = [pool.submit(run_one, args.solver, args.bin, args.timeout, corpus, r["track"], r["task"])
                   for r in tasks]
        for fut in concurrent.futures.as_completed(futures):
            out.write("\t".join(fut.result()) + "\n")
            out.flush()
            done += 1
            if done % 100 == 0:
                print(f"{done}/{len(tasks)}", file=sys.stderr)
    print(f"{len(tasks)} tasks -> {args.out}")


def cmd_compare(args):
    expected = {r["task"]: r for r in load_tsv(EXPECTED)}
    status = 0
    loaded = []
    for path in args.results:
        rows = load_tsv(path)
        loaded.append((path, {r["task"]: r["verdict"] for r in rows}))
        print(f"== {path}")
        print(f"{'track':10} {'tasks':>6} {'sat':>6} {'unsat':>6} {'unknown':>8} {'timeout':>8} "
              f"{'error':>6} {'wrong':>6}")
        wrong = []
        for track in TRACKS:
            mine = [r for r in rows if r["track"] == track]
            if not mine:
                continue
            count = {v: sum(r["verdict"] == v for r in mine)
                     for v in ("sat", "unsat", "unknown", "timeout", "error")}
            bad = [r for r in mine if r["verdict"] in ("sat", "unsat")
                   and expected[r["task"]]["expected"] not in ("-", r["verdict"])]
            wrong += bad
            print(f"{track:10} {len(mine):>6} {count['sat']:>6} {count['unsat']:>6} "
                  f"{count['unknown']:>8} {count['timeout']:>8} {count['error']:>6} {len(bad):>6}")
        for r in wrong:
            e = expected[r["task"]]
            print(f"  wrong: {r['task']}: {r['verdict']}, expected {e['expected']} ({e['basis']})")
            if e["basis"].endswith("_validated"):
                status = 1
    # Check pairwise cross-solver disagreements (`sat` vs `unsat`) across inputs.
    for i in range(len(loaded)):
        for j in range(i + 1, len(loaded)):
            p1, m1 = loaded[i]
            p2, m2 = loaded[j]
            disagree = [
                (t, v1, m2[t])
                for t, v1 in m1.items()
                if v1 in ("sat", "unsat") and m2.get(t) in ("sat", "unsat") and v1 != m2[t]
            ]
            if disagree:
                print(f"== DISAGREEMENTS: {p1} vs {p2} ({len(disagree)})")
                for t, v1, v2 in disagree:
                    print(f"  disagree: {t}: {p1}={v1}, {p2}={v2}")
                status = 1
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("expected", help="rebuild expected.tsv from the corpus .yml files")
    p.add_argument("--corpus", default=str(CORPUS))
    p.add_argument("--out", default=str(EXPECTED))
    p = sub.add_parser("run", help="run a solver over the corpus")
    p.add_argument("--solver", choices=("nixie", "eldarica", "z3"), required=True)
    p.add_argument("--bin", required=True)
    p.add_argument("--corpus", default=str(CORPUS))
    p.add_argument("--track", choices=TRACKS)
    p.add_argument("--timeout", type=int, default=60)
    p.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--out", required=True)
    p = sub.add_parser("compare", help="count solved and wrong answers per track")
    p.add_argument("results", nargs="+")
    args = parser.parse_args()
    if args.cmd == "expected":
        cmd_expected(args)
    elif args.cmd == "run":
        cmd_run(args)
    else:
        sys.exit(cmd_compare(args))


if __name__ == "__main__":
    main()
