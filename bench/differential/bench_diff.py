#!/usr/bin/env python3
"""Differential soundness/perf bench: run an nixie binary on a pinned SMT-LIB
sample and compare every verdict against z3, with optional **model
validation** and a **family-neighbour** trust analysis.

This is the harness that found the `vhard7` regression 9,858 passing tests did
not. The sample (`sample/selected.json`, seed 20260807,
270 instances across all QF_* logics) is checked in so every run is over the
*same* instances and directly comparable across builds/PRs.

Use:
  # build the solver under test, then:
  python3 bench/differential/bench_diff.py --bin target/release/nixie
  # label it for the report:
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label integrate
  # PR soundness gate (verdict-only; no z3 needed):
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label pr
  # re-score a build WITH model validation + family check (needs z3 on PATH):
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label oz --validate-models
  # regress against a committed baseline summary.json (fails on completeness loss / new unsoundness):
  python3 bench/differential/bench_diff.py --bin ... --label pr --baseline bench/differential/results/main/summary.json
  # the seeded differential: once unseeded and once per seed, NIXIE_SAT_SEED set
  # for the child (ten cells at a time; verdicts do not depend on --jobs, times do):
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label seeds --seeds 1-10 --jobs 10
  # the cells a 10 s run never decided, at a 60 s cap under ten seeds (the model
  # check gets the cap the verdict run got):
  python3 bench/differential/bench_diff.py --bin target/release/nixie --label cap60 \
      --cells bench/differential/sample/never_at_10s_2026-12-24.txt --seeds 1-10 --timeout 60 --validate-models --jobs 10

Why seeds: NIXIE_SAT_SEED is the row that seeds the SAT core's search, so an
SMT cell has one trajectory per seed and an unseeded run checks one of them.
A seeded run is the soundness gate for a change that touches how the search
chooses (phase saving, activity bumps, any draw from the core's generator),
and for a periodic check; the unseeded run stays the gate for everything else.

Outputs (under --out, default bench/differential/results/<label>/):
  results.jsonl   per-instance: path, logic, family, z3 verdict, nixie verdict,
                  time, and (with --validate-models) model_status.
  unsound.json    every instance where nixie disagrees with z3 on a sat/unsat.
  summary.json    solved / agree / disagree / timeouts / PAR-2 + (with
                  --validate-models) model-validity, family-suspect and trusted
                  counts (see TRUST MODEL below).
  families.json   per-family rollup (disagreements, sat model status) – the
                  family-neighbour view.
  summary.json    records the arm's `seed` (null: unseeded), so a --baseline
                  is compared with the arm it was measured on.

With --seeds the four files are written once per arm under seed_<arm>/ (the
unseeded arm's directory is seed_none/), and beside them:
  seeds.json      the cross-arm analysis: per-arm summaries; every (cell, arm)
                  pair and how many were decided; decisive verdicts that
                  disagree with z3; cells two arms decided differently; cells
                  decided by no arm; cells by the number of arms that decided
                  them; the model counts; and, with the unseeded arm, the cells
                  it leaves undecided that a seed decides and the reverse.

Exit codes:
  1  if any *soundness* disagreement (nixie sat where z3 unsat, or vice-versa)
     is found – this gates a PR. Timeouts/unknown are not soundness failures;
     a crash is (any exit but 0 and the cap's: the solver stopped without an
     answer, whatever it printed first). With --seeds, in any arm – and also
     if two arms decided one cell
     differently, which is a wrong verdict with no oracle needed (on the
     pinned sample every cell has a decisive z3 verdict, so a split is a
     disagreement there too; the check is for a cell z3 leaves open, and for
     a run without z3).
  2  if --baseline is given and a regression is detected relative to it
     (agree_z3 down, or disagree_soundness up, or a previously-agreeing
     instance now disagrees). With --seeds the baseline is compared with the
     arm of its own seed (a summary.json without `seed` is an unseeded run).
     Reported in addition to the soundness exit.
  Note: the instances pinned in nixie-solver/tests/known_unsound_regressions.rs
  are regressions held by tests, not open bugs: four of them are in the sample
  and answer correctly (unsat, or unknown at the cap), so they do not trip
  exit 1. The completeness signal is in summary.json, not the exit code.

TRUST MODEL (what "solved" means under model validation)
--------------------------------------------------------
z3's embedded verdict is the satisfiability oracle: an nixie `sat` that agrees
with z3 IS a correct answer (the instance genuinely is satisfiable). But
"correct" and "trustworthy-as-evidence-to-port" differ. We report:

  sat_model_valid    nixie sat, z3 sat, and oziz's emitted model is *consistent*
                     with the assertions (z3: asserts∧model = sat). Real solve.
  sat_model_invalid  nixie sat but its model contradicts the assertions (z3:
                     asserts∧model = unsat). The sat is bogus OR the model
                     emitter is broken – either way, not trustworthy evidence.
  sat_family_suspect an agreeing sat that lives in a family containing ANY
                     disagreement (verdict or model_invalid) for this solver.
                     The QF_ANIA pattern: one over-eager-sat mechanism scores
                     on the satisfiable half and errs on the unsatisfiable
                     half. Family flag = "don't credit this as a real capability."
  sat_trusted        agreeing sat AND model_valid AND not family_suspect.
                     The number to plan ports against.

The completeness count stays `agree_z3` (a correct verdict is a correct
verdict); `sat_trusted` is the *portable* subset. Reporting both keeps a model
*emission* bug (cheap fix) from being conflated with a missing capability.

z3 verdicts are read from the checked-in sample (regenerate with z3_screen.py
only when the corpus changes). z3 itself is re-run ONLY under
--validate-models (to evaluate oziz's models); the bare gate never calls z3.
"""
from __future__ import annotations
import argparse, json, os, re, signal, subprocess, sys, tempfile, time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAMPLE = HERE / "sample" / "selected.json"
REPO = HERE.parent.parent  # nixie/ repo root (bench/differential/ -> repo)

VERDICTS = ("sat", "unsat", "unknown")
DECISIVE = ("sat", "unsat")

# The environment row that seeds the SAT core's search (agent/memory/guides/
# environment.md): an SMT cell's trajectory is a function of it.
SEED_VAR = "NIXIE_SAT_SEED"


def parse_status(text: str, rc: int, dt: float, timeout: float) -> str:
    res = "unknown"
    for line in text.lower().splitlines():
        s = line.strip()
        if s == "sat": res = "sat"
        elif s == "unsat": res = "unsat"
        elif s == "unknown": res = "unknown"
    # No explicit verdict + killed by timeout => "timeout". Keep all verdicts
    # lowercase so the summary's set-membership checks are case-consistent.
    if res == "unknown" and (rc == 124 or dt >= timeout - 0.05):
        return "timeout"
    # A process that stopped any other way than by answering or by the cap
    # did not answer, whatever it printed first: a solver that aborts after
    # its verdict line is a crash with a verdict beside it, and the verdict
    # must not hide it.  (Until 2026-12-25 this was filed as `unknown`, and
    # so counted among the undecided: the near-limit crashes of that day's
    # study were invisible here.)  The exit code is in the row.
    if rc != 0:
        return "crash"
    return res


def run_one(cmd, path, timeout, stdin_text=None, env=None):
    """Run cmd[+path] (or cmd with stdin_text if given) under `env` (None: the
    caller's). Returns (dt, status, rc)."""
    t0 = time.perf_counter()
    try:
        if stdin_text is not None:
            p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True, start_new_session=True,
                                 env=env)
        else:
            p = subprocess.Popen(cmd + [str(path)], stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True, start_new_session=True,
                                 env=env)
        try:
            out, err = p.communicate(input=stdin_text, timeout=timeout + 1.0)
        except subprocess.TimeoutExpired:
            try: os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            try: p.communicate(timeout=1)
            except Exception: pass
            return timeout, "timeout", 124
        dt = time.perf_counter() - t0
        text = (out or "") + "\n" + (err or "")
        return dt, parse_status(text, p.returncode, dt, timeout), p.returncode
    except Exception as e:
        return time.perf_counter() - t0, f"ERR:{e}", -1


# ───────────────────────── family key ──────────────────────────────────────
# SMT-LIB layout: smt-lib/non-incremental/<LOGIC>/<FAMILY>/.../<file>.smt2
# The "family" is the benchmark series right under the logic dir, so e.g.
# QF_ANIA/20211213-GrandProduct-Ozdemir/{sound,unsound}/* collapse to one
# family – which is exactly what lets the neighbour check catch the ANIA
# over-eager-sat pattern (err on sound/*, score on unsound/*).
def family_key(logic: str, path: str) -> str:
    needle = "/" + logic + "/"
    i = path.find(needle)
    if i < 0:
        # fall back: parent directory
        return f"{logic}/{Path(path).parent.name}"
    after = path[i + len(needle):]
    return f"{logic}/{after.split('/')[0]}"


# ─────────────────────── model validation (z3-based) ───────────────────────
def build_model_probe_script(orig_text: str) -> str:
    """Strip trailing (check-sat)/(exit) so our appended (check-sat)(get-model)
    are actually parsed (execute_script breaks on Command::Exit). Returns a
    script that re-checks then requests the model."""
    t = orig_text
    i = t.rfind("(check-sat)")
    if i != -1:
        t = t[:i]
    return t + "\n(check-sat)\n(get-model)\n"


_DEF_RE = re.compile(
    r"\(define-fun\s+(\S+)\s*\(([^)]*)\)\s+(\S+)\s+(.*?)\)\s*(?=\(define-fun|\Z)",
    re.S,
)


def parse_define_funs(model_text: str):
    """Return list of (name, args, sort, val) for each define-fun in the model."""
    return [(m.group(1), m.group(2).strip(), m.group(3), m.group(4).strip())
            for m in _DEF_RE.finditer(model_text)]


# Declared nullary symbols, preserving the EXACT token the file uses (incl.
# SMT-LIB |...| quoting). A model pin must use the file's exact token or it
# references a disconnected fresh symbol: `hc(18,17)` pinned bare while the
# file declares `|hc(18,17)|` makes z3 parse the pin as the application
# `hc (18 17)` and return a spurious verdict. Keyed by the *unquoted* name.
_DECL_FUN_RE = re.compile(r"\(declare-fun\s+(\S+)\s+\(\)\s")
_DECL_CONST_RE = re.compile(r"\(declare-const\s+(\S+)\s")


def _declared_nullary_tokens(orig_text: str):
    decl = {}
    for rx in (_DECL_FUN_RE, _DECL_CONST_RE):
        for m in rx.finditer(orig_text):
            tok = m.group(1)
            decl[tok.strip("|")] = tok
    return decl


def build_z3_consistency_script(orig_text: str, defs) -> str:
    """Build (asserts ∧ model) for z3. Each nullary define-fun is pinned to its
    value via (assert (= TOKEN val)) where TOKEN is the *exact* declared symbol
    (matching the file's |...| quoting); model names not present as declared
    nullary symbols are skipped (internal auxiliaries, not user variables).
    Unknown idents in val (e.g. oziz's @uc_I_N uninterpreted witnesses) are
    declared. Function models are SKIPPED – this can only make the check
    *lenient* (more 'sat'), never a false 'unsat', because (G_constants ∧ F)
    unsat already implies no function extension rescues F, hence oziz's claimed
    model can't satisfy F.
    """
    head = orig_text
    i = head.rfind("(check-sat)")
    if i != -1:
        head = head[:i]
    decl = _declared_nullary_tokens(orig_text)
    declared = set(decl.values())
    extra_decl = set()
    pins = []
    skipped_fn = 0
    skipped_undeclared = 0
    for name, args, sort, val in defs:
        if args:
            skipped_fn += 1
            continue
        key = name.strip("|")
        if key not in decl:
            # Not a declared nullary user symbol (internal aux / function
            # arg). Pinning it by a bare name would risk the quoting bug; skip.
            skipped_undeclared += 1
            continue
        tok = decl[key]
        for ident in re.findall(r"[@!][A-Za-z0-9_]+", val):
            if ident not in declared and ident not in extra_decl:
                extra_decl.add(ident)
                head += f"\n(declare-const {ident} {sort})"
        pins.append(f"(assert (= {tok} {val}))")
    body = (head + "\n" + "\n".join(pins)
            + f"\n; pinned {len(pins)} declared nullary symbol(s); "
            f"skipped {skipped_fn} function model(s), {skipped_undeclared} undeclared\n"
            "(check-sat)\n")
    return body


def z3_eval_model(z3_bin, script, timeout):
    """Return 'sat' | 'unsat' | 'unknown' | 'ERR:...' from z3 -in."""
    try:
        r = subprocess.run([z3_bin, "-in"], input=script, capture_output=True,
                           text=True, timeout=timeout + 1.0)
    except subprocess.TimeoutExpired:
        return "unknown"   # subprocess.run already reaped the child
    except Exception as e:
        return f"ERR:{e}"
    for line in reversed((r.stdout or "").splitlines()):
        s = line.strip().lower()
        if s in VERDICTS:
            return s
    return "ERR:" + (r.stdout or r.stderr or "").strip().replace("\n", " ")[:160]


def validate_model(z3_bin, nixie_bin, nixie_extra, path, orig_text, timeout, env=None):
    """Re-run oziz under `env` (the arm's seed: the model must come from the
    trajectory that answered) to emit a model, then ask z3 if asserts∧model
    is consistent. Returns (model_status, detail):
      model_status ∈ {valid, invalid, emit_failed, z3_err}
    """
    probe = build_model_probe_script(orig_text)
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
        tf.write(probe)
        tmp = tf.name
    cmd = [nixie_bin] + (nixie_extra.split() if nixie_extra else [])
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd + [tmp], capture_output=True, text=True,
                           timeout=timeout + 1.0, env=env)
        out = r.stdout or ""
        dt2 = time.perf_counter() - t0
        st2 = parse_status(out + "\n" + (r.stderr or ""), r.returncode, dt2, timeout)
    except subprocess.TimeoutExpired:
        try: os.unlink(tmp)
        except OSError: pass
        return "emit_failed", f"model-run timeout (>{timeout:.0f}s)"
    except Exception as e:
        try: os.unlink(tmp)
        except OSError: pass
        return "emit_failed", f"model-run err: {e}"
    try: os.unlink(tmp)
    except OSError: pass
    # The model-run's own verdict (should be sat; non-determinism → emit_failed)
    if st2 != "sat":
        return "emit_failed", f"model-run verdict={st2} (dt={dt2:.2f}s)"
    # model text = everything after the last standalone 'sat' verdict line
    parts = out.split("\n")
    last_sat = max((idx for idx, ln in enumerate(parts) if ln.strip() == "sat"),
                   default=-1)
    model_text = "\n".join(parts[last_sat + 1:])
    defs = parse_define_funs(model_text)
    if not defs:
        return "emit_failed", "no define-fun in emitted model"
    script = build_z3_consistency_script(orig_text, defs)
    zr = z3_eval_model(z3_bin, script, timeout)
    if zr == "unsat":
        return "invalid", "z3: asserts∧model unsat (model contradicts assertions)"
    if zr == "sat":
        return "valid", f"z3: consistent ({len(defs)} define-fun(s) pinned)"
    if zr == "unknown":
        return "valid", "z3: unknown (treated as consistent – not a bad-model signal)"
    return "z3_err", zr


# ────────────────────────────── seeds ────────────────────────────────────────
def parse_seeds(text):
    """'1-10', '1,2,5', '1-3 7' -> [1, ..., 10]; '' or 'none' -> []. 0 is
    refused: it is xorshift64's fixed point, every draw the same, and the
    guide says seeds start at 1. So is anything past a u64, which the row
    would not parse."""
    seeds, seen = [], set()
    for tok in re.split(r"[,\s]+", text.strip()):
        if not tok or tok.lower() == "none":
            continue
        m = re.fullmatch(r"([0-9]+)-([0-9]+)", tok)
        if m:
            lo, hi = int(m.group(1)), int(m.group(2))
            if hi < lo:
                sys.exit(f"error: --seeds range {tok!r} runs backwards")
            part = range(lo, hi + 1)
        elif re.fullmatch(r"[0-9]+", tok):
            part = [int(tok)]
        else:
            sys.exit(f"error: --seeds {tok!r} is neither a seed nor a range")
        for k in part:
            if k == 0:
                sys.exit(f"error: --seeds 0: 0 is xorshift64's fixed point, every draw "
                         f"the same; seeds start at 1")
            if k >= 2 ** 64:
                sys.exit(f"error: --seeds {k}: past u64, which the {SEED_VAR} row parses")
            if k not in seen:
                seen.add(k)
                seeds.append(k)
    return seeds


def arm_env(seed):
    """The child's environment for one arm: the caller's, with the row set to
    the seed or removed – so a `NIXIE_SAT_SEED` in the shell is overridden and
    the unseeded arm is unseeded."""
    env = dict(os.environ)
    if seed is None:
        env.pop(SEED_VAR, None)
    else:
        env[SEED_VAR] = str(seed)
    return env


def arm_name(seed):
    return "none" if seed is None else str(seed)


def select_cells(insts, cells_path):
    """Keep the sample's instances named in the file, one path per line (# and
    blank lines ignored), in sample order. The file selects: it cannot add a
    cell, because the sample's z3 verdicts are what a verdict is held against."""
    want = []
    for ln in Path(cells_path).read_text().splitlines():
        ln = ln.split("#", 1)[0].strip()
        if ln:
            want.append(ln)
    if not want:
        sys.exit(f"error: --cells {cells_path} names no cell")
    by_path = {it["path"]: it for it in insts}
    missing = [p for p in want if p not in by_path]
    if missing:
        sys.exit(f"error: --cells {cells_path}: {len(missing)} path(s) are not in the pinned "
                 f"sample, e.g. {missing[0]}")
    keep = set(want)
    return [it for it in insts if it["path"] in keep]


# ────────────────────────────── main ────────────────────────────────────────
def bench_instance(args, cmd, env, seed, it):
    """One cell: the timed run, its verdict, and – under --validate-models and
    a sat – the model check, under the same seed as the run that answered."""
    path = REPO / it["path"]
    orig = path.read_text()
    dt, res, rc = run_one(cmd, path, args.timeout, env=env)
    gold = it["z3_res"]
    row = {"path": it["path"], "logic": it["logic"],
           "family": family_key(it["logic"], it["path"]),
           "file": path.name, "z3_res": gold, "z3_s": it["z3_s"],
           "res": res, "s": round(dt, 6), "rc": rc, "model_status": None,
           "seed": seed}
    soundness_bad = res in DECISIVE and gold in DECISIVE and res != gold
    row["soundness_bad"] = soundness_bad
    if args.validate_models and res == "sat":
        # the model run gets the cap the verdict run got: a cell that takes
        # 40 s to decide takes about as long to decide again with a model
        ms, detail = validate_model(args.z3, args.bin, args.extra, path, orig,
                                    args.timeout, env=env)
        row["model_status"] = ms
        row["model_detail"] = detail
    return row


def _print_row(it, r):
    name = r["file"]
    short = name if len(name) <= 40 else name[:37] + "..."
    mtag = ""
    if r["model_status"]:
        mtag = {"valid": "ok", "invalid": "BAD-MODEL",
                "emit_failed": "no-model", "z3_err": "z3-err"}.get(r["model_status"], r["model_status"])
    flag = "  *UNSAFE*" if r["soundness_bad"] else ""
    print(f"{it['logic']:<10} {short:<40} {r['z3_res']:>5} {r['res']:>6} {r['s']:8.3f}{flag}  {mtag}",
          flush=True)


def _families(rows):
    """The family-neighbour analysis (needs all rows): per-family counts, and
    which families carry a disagreement or an invalid-model sat – which marks
    every row of that family. Returns (fam_bad, fam_counts)."""
    fam_bad = defaultdict(bool)
    fam_counts = defaultdict(lambda: {"n": 0, "disagree": 0, "sat": 0,
                                      "sat_valid": 0, "sat_invalid": 0})
    for r in rows:
        f = r["family"]; fc = fam_counts[f]; fc["n"] += 1
        if r["res"] in DECISIVE: fc[r["res"]] = fc.get(r["res"], 0) + 1
        if r["soundness_bad"]: fc["disagree"] += 1
        if r["model_status"] == "invalid": fc["sat_invalid"] += 1
        if r["model_status"] == "valid": fc["sat_valid"] += 1
        if r["soundness_bad"] or r["model_status"] == "invalid":
            fam_bad[f] = True
    for r in rows:
        r["family_suspect"] = fam_bad.get(r["family"], False)
    return fam_bad, fam_counts


def run_arm(args, cmd, insts, seed, outdir):
    """One arm over every instance: the cells `args.jobs` at a time, printed
    and written in sample order (at --jobs 1 this is the sequential loop the
    script always ran); then the family analysis, the four files and the
    per-arm summary. Returns (rows, summary)."""
    outdir.mkdir(parents=True, exist_ok=True)
    env = arm_env(seed)
    print(f"# label={args.label} arm={arm_name(seed)} {SEED_VAR}={env.get(SEED_VAR, '<unset>')} "
          f"bin={args.bin} timeout={args.timeout}s n={len(insts)} "
          f"validate_models={args.validate_models} jobs={args.jobs}", flush=True)
    hdr = f"{'logic':<10} {'file':<40} {'z3':>5} {'nixie':>6} {'nixie_s':>8}  model"
    print(hdr); print("-" * len(hdr))
    rows = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        futs = [ex.submit(bench_instance, args, cmd, env, seed, it) for it in insts]
        for i, f in enumerate(futs, 1):
            r = f.result()
            rows.append(r)
            _print_row(insts[i - 1], r)
            if i % 20 == 0:
                _flush(outdir, rows)

    fam_bad, fam_counts = _families(rows)
    _flush(outdir, rows)
    unsound = [r for r in rows if r["soundness_bad"]]
    crashed = [r for r in rows if r["res"] == "crash"]
    (outdir / "unsound.json").write_text(json.dumps(unsound, indent=2))
    (outdir / "families.json").write_text(json.dumps(fam_counts, indent=2, default=dict))
    summary = _summary(rows, args, fam_counts)
    (outdir / "summary.json").write_text(json.dumps(summary, indent=2))
    _print_summary(summary, unsound, crashed, fam_counts, outdir)
    return rows, summary


def _cross_seed(arms):
    """Across arms. A cell's decisive verdicts over the arms must be one value:
    two is a wrong verdict with no oracle needed. Where z3's verdict is
    decisive a split is a disagreement as well; the check is for a cell z3
    left open, and for a run that never calls z3. `arms` is an ordered list of
    (seed, rows, summary)."""
    verdict = defaultdict(dict)      # path -> {arm: res}
    meta = {}                        # path -> a row: logic, z3_res
    model = {}                       # (path, arm) -> model_status
    for seed, rows, _ in arms:
        for r in rows:
            a = arm_name(seed)
            verdict[r["path"]][a] = r["res"]
            meta[r["path"]] = r
            if r["model_status"]:
                model[(r["path"], a)] = r["model_status"]
    by_cell = defaultdict(dict)      # path -> {arm: decisive res}
    for p, by in verdict.items():
        for a, v in by.items():
            if v in DECISIVE:
                by_cell[p][a] = v
    wrong = sorted(({"path": p, "logic": meta[p]["logic"], "arm": a, "res": v,
                     "z3_res": meta[p]["z3_res"]}
                    for p, by in by_cell.items() for a, v in by.items()
                    if meta[p]["z3_res"] in DECISIVE and v != meta[p]["z3_res"]),
                   key=lambda w: (w["path"], w["arm"]))
    split = {p: dict(by) for p, by in sorted(by_cell.items()) if len(set(by.values())) > 1}
    never = sorted(p for p in verdict if p not in by_cell)
    coverage = defaultdict(lambda: [0, 0])   # logic -> [decided once at least, cells]
    for p in verdict:
        coverage[meta[p]["logic"]][1] += 1
        coverage[meta[p]["logic"]][0] += p in by_cell
    c = {
        "seeds": [arm_name(s) for s, _, _ in arms],
        "n": len(verdict),
        "arms": {arm_name(s): summ for s, _, summ in arms},
        "pairs": sum(len(by) for by in verdict.values()),
        "decisive": sum(len(by) for by in by_cell.values()),
        "disagree_z3": wrong,
        "split_cells": split,
        "crash": sum(summ.get("crash", 0) for _, _, summ in arms),
        "crashed": [{"path": r["path"], "arm": arm_name(s)} for s, rows_, _ in arms
                    for r in rows_ if r["res"] == "crash"],
        "decided_by_any": len(by_cell),
        "never_decided": never,
        "decided_by_k_arms": {str(k): n for k, n in
                              sorted(Counter(len(by) for by in by_cell.values()).items())},
        "models_valid": sum(1 for m in model.values() if m == "valid"),
        "model_invalid": sorted({"path": p, "arm": a} for (p, a), m in model.items()
                                if m == "invalid"),
        "emit_failed": sum(1 for m in model.values() if m in ("emit_failed", "z3_err")),
        "by_logic": {l: v for l, v in sorted(coverage.items(), key=lambda kv: -kv[1][1])},
    }
    if any(s is None for s, _, _ in arms):
        c["unseeded"] = {
            "decided": sum("none" in by for by in by_cell.values()),
            "left_undecided_that_a_seed_decides":
                sorted(p for p, by in by_cell.items() if "none" not in by),
            "only_the_unseeded_arm_decides":
                sorted(p for p, by in by_cell.items() if set(by) == {"none"}),
        }
    return c


def _print_cross(c, root):
    print(f"\n{'=' * 78}\n# ACROSS ARMS  ({len(c['seeds'])} arms: {', '.join(c['seeds'])})")
    print("arm    solved agree disagree unknown  crash  models valid/total  invalid")
    for a, s in c["arms"].items():
        line = (f"{a:<6} {s['solved']:>6} {s['agree_z3']:>5} "
                f"{s['disagree_soundness']:>9} {s['timeout_or_unknown']:>7} {s.get('crash', 0):>6}")
        if "sat_model_valid" in s:
            line += f"  {s['sat_model_valid']:>9}/{s['sat_total']:<6}  {s['sat_model_invalid']}"
        print(line)
    print(f"\n(cell, arm) pairs: {c['pairs']}; decided: {c['decisive']}; "
          f"decisive verdicts disagreeing with z3: {len(c['disagree_z3'])}")
    for w in c["disagree_z3"][:10]:
        print(f"   DISAGREES  arm {w['arm']}: {w['res']} (z3 {w['z3_res']})  {w['path']}")
    print(f"cells with two decisive verdicts across arms: {len(c['split_cells'])}")
    for p, by in list(c["split_cells"].items())[:10]:
        print(f"   TWO VERDICTS  {by}  {p}")
    print(f"cells decided by at least one arm: {c['decided_by_any']} of {c['n']}; "
          f"never decided: {len(c['never_decided'])}")
    print("cells by the number of arms that decided them:", c["decided_by_k_arms"])
    print(f"models: valid {c['models_valid']}, invalid {len(c['model_invalid'])}, "
          f"none emitted {c['emit_failed']}")
    if "unseeded" in c:
        u = c["unseeded"]
        print(f"the unseeded arm decides {u['decided']}; cells it leaves undecided that a seed "
              f"decides: {len(u['left_undecided_that_a_seed_decides'])}; "
              f"cells only it decides: {len(u['only_the_unseeded_arm_decides'])}")
    print("logic: decided at least once / cells")
    for l, (k, n) in c["by_logic"].items():
        print(f"  {l:<10} {k:>3} / {n}")
    if c["never_decided"]:
        print("never decided (first 12):")
        for p in c["never_decided"][:12]:
            print("  ", p)
    print(f"# wrote {root / 'seeds.json'}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True, help="nixie binary to test")
    ap.add_argument("--label", default="nixie", help="label for the results dir")
    ap.add_argument("--timeout", type=float, default=10.0)
    ap.add_argument("--jobs", type=int, default=1,
                    help="cells at a time within an arm (default 1: sequential). "
                         "Verdicts do not depend on it; the per-cell times do")
    ap.add_argument("--out", default=None)
    ap.add_argument("--extra", default="-q", help="extra args to the nixie binary")
    ap.add_argument("--validate-models", action="store_true",
                    help="z3-based model validation for every sat (needs z3)")
    ap.add_argument("--z3", default="z3", help="z3 binary for --validate-models")
    ap.add_argument("--baseline", default=None,
                    help="path to a baseline summary.json; exit 2 on regression")
    ap.add_argument("--limit", type=int, default=0,
                    help="run only the first N instances (0 = all; for fast slicing)")
    ap.add_argument("--logic", default="",
                    help="comma-separated logic filter, e.g. QF_ANIA,QF_BV (empty = all)")
    ap.add_argument("--cells", default=None,
                    help="a file of sample paths, one per line: run those cells only, in sample "
                         "order (they select from the sample; they cannot add to it)")
    ap.add_argument("--seeds", default=None,
                    help="also run once per seed, after the unseeded arm: '1-10', '1,2,5'. "
                         "One directory per arm and seeds.json; exit 1 also on a cell "
                         "two arms decided differently")
    args = ap.parse_args()
    seeds = parse_seeds(args.seeds) if args.seeds is not None else []

    sample = json.loads(SAMPLE.read_text())
    insts = sample["instances"]
    if args.logic:
        want = {x.strip().upper() for x in args.logic.split(",") if x.strip()}
        insts = [it for it in insts if it["logic"].upper() in want]
    if args.cells:
        insts = select_cells(insts, args.cells)
    if args.limit > 0:
        insts = insts[:args.limit]
    missing_root = next((REPO / it["path"] for it in insts if not (REPO / it["path"]).exists()), None)
    if missing_root is not None:
        sys.exit(f"error: corpus file not present: {missing_root}\n"
                 f"       smt-lib is .gitignore'd benchmark data, not tracked. "
                 f"Fetch the SMT-LIB corpus under smt-lib/ before running (see README.md).")
    outdir = Path(args.out) if args.out else HERE / "results" / args.label
    outdir.mkdir(parents=True, exist_ok=True)

    if args.validate_models:
        z3chk = subprocess.run([args.z3, "--version"], capture_output=True, text=True)
        if z3chk.returncode != 0:
            sys.exit(f"error: --validate-models needs z3 on PATH (--z3={args.z3}), "
                     f"not found: {z3chk.stderr.strip()}")

    cmd = [args.bin] + (args.extra.split() if args.extra else [])

    if not seeds:
        rows, summary = run_arm(args, cmd, insts, None, outdir)
        exit_code = 1 if summary["disagree_soundness"] or summary["crash"] else 0
        if args.baseline:
            if (reg := _regression(args.baseline, summary, rows)):
                _print_regression(reg)
                exit_code = max(exit_code, 2)
        sys.exit(exit_code)

    # the seeded differential: the unseeded arm first, then one per seed
    arms = []
    for n, seed in enumerate([None] + seeds, 1):
        print(f"\n{'=' * 78}\n# arm {n}/{len(seeds) + 1}: {arm_name(seed)}", flush=True)
        arms.append((seed,) + run_arm(args, cmd, insts, seed, outdir / f"seed_{arm_name(seed)}"))
    cross = _cross_seed(arms)
    (outdir / "seeds.json").write_text(json.dumps(cross, indent=2))
    _print_cross(cross, outdir)
    exit_code = 1 if cross["disagree_z3"] or cross["split_cells"] or cross["crash"] else 0
    if args.baseline:
        bl = json.loads(Path(args.baseline).read_text())
        want = bl.get("seed")   # absent or null: an unseeded run
        same = [a for a in arms if a[0] == want]
        if not same:
            print(f"\n# --baseline: its summary was measured with seed={want}; this run has no "
                  f"such arm, so there is no regression check")
        elif (reg := _regression(args.baseline, same[0][2], same[0][1])):
            _print_regression(reg)
            exit_code = max(exit_code, 2)
    sys.exit(exit_code)


def _print_regression(reg):
    print("\n# REGRESSION vs baseline:")
    for line in reg:
        print(f"  {line}")


def _flush(outdir, rows):
    (outdir / "results.jsonl").write_text(
        "\n".join(json.dumps(r, default=str) for r in rows) + "\n")


def _summary(rows, args, fam_counts):
    solved = sum(1 for r in rows if r["res"] in ("sat", "unsat"))
    agree = sum(1 for r in rows if r["res"] == r["z3_res"])
    disagree = sum(1 for r in rows if r["soundness_bad"])
    to = sum(1 for r in rows if r["res"] in ("timeout", "unknown"))
    crash = sum(1 for r in rows if r["res"] == "crash")
    par2 = sum(r["s"] if r["res"] in ("sat", "unsat") else 2 * args.timeout for r in rows)
    s = {"label": args.label, "n": len(rows), "solved": solved,
         "agree_z3": agree, "disagree_soundness": disagree,
         "timeout_or_unknown": to, "crash": crash, "par2": round(par2, 2),
         "seed": rows[0]["seed"] if rows else None}
    # sat-direction trust breakdown (only meaningful with model validation)
    sat_rows = [r for r in rows if r["res"] == "sat"]
    s["sat_total"] = len(sat_rows)
    if args.validate_models:
        sv = sum(1 for r in sat_rows if r["model_status"] == "valid")
        si = sum(1 for r in sat_rows if r["model_status"] == "invalid")
        se = sum(1 for r in sat_rows if r["model_status"] in ("emit_failed", "z3_err"))
        s["sat_model_valid"] = sv
        s["sat_model_invalid"] = si
        s["sat_model_emit_failed"] = se
        # trusted sat = agreeing sat, model valid, and no family disagreement
        trusted = sum(1 for r in sat_rows
                      if r["res"] == r["z3_res"] and r["model_status"] == "valid"
                      and not r["family_suspect"])
        s["sat_family_suspect"] = sum(1 for r in sat_rows if r["family_suspect"])
        s["sat_trusted"] = trusted
        # unsat can never be faked by an over-eager-sat mechanism, so an
        # agreeing unsat is trusted by construction.
        s["unsat_trusted"] = sum(1 for r in rows if r["res"] == "unsat" and r["res"] == r["z3_res"])
        s["trusted_total"] = s["sat_trusted"] + s["unsat_trusted"]
    return s


def _regression(baseline_path, summary, rows):
    bl = json.loads(Path(baseline_path).read_text())
    msgs = []
    # trusted_total is the primary completeness metric when model validation
    # ran (it is what the solver can actually back up). agree_z3 is the fallback
    # for bare-gate runs that did not call z3.
    if "trusted_total" in bl and "trusted_total" in summary:
        if summary["trusted_total"] < bl["trusted_total"]:
            msgs.append(f"trusted_total regressed: {bl['trusted_total']} -> {summary['trusted_total']}")
    elif summary["agree_z3"] < bl.get("agree_z3", summary["agree_z3"]):
        msgs.append(f"agree_z3 regressed: {bl.get('agree_z3')} -> {summary['agree_z3']}")
    if summary["disagree_soundness"] > bl.get("disagree_soundness", 0):
        msgs.append(f"disagree_soundness increased: {bl.get('disagree_soundness')} -> {summary['disagree_soundness']}")
    if summary.get("crash", 0) > bl.get("crash", 0):
        msgs.append(f"crashes: {bl.get('crash', 0)} -> {summary.get('crash', 0)} (a baseline without the "
                    "count predates it and reads as 0)")
    return msgs


def _print_summary(summary, unsound, crashed, fam_counts, outdir):
    print("\n# SUMMARY")
    if "trusted_total" in summary:
        # trusted_total is the primary, honest number: what the solver can
        # actually back up with a model. solved/agree_z3 overstate it.
        print(f"TRUSTED_TOTAL={summary['trusted_total']} "
              f"(sat_trusted={summary['sat_trusted']} + unsat_trusted={summary['unsat_trusted']})  "
              f"<-- primary metric")
        print(f"  solved={summary['solved']} agree_z3={summary['agree_z3']} "
              f"(secondary; solved overstates by counting unjustified sats)")
    else:
        print(f"solved={summary['solved']} agree_z3={summary['agree_z3']} "
              f"(bare gate; run --validate-models for the trusted_total headline)")
    print(f"  disagree(soundness)={summary['disagree_soundness']} "
          f"timeout/unknown={summary['timeout_or_unknown']} crash={summary['crash']} "
          f"par2={summary['par2']:.2f}")
    for r in crashed:
        print(f"  *CRASH* rc={r['rc']} {r['path']}")
    if "sat_model_valid" in summary:
        print(f"  sat: total={summary['sat_total']} model_valid={summary['sat_model_valid']} "
              f"model_invalid={summary['sat_model_invalid']} emit_failed={summary['sat_model_emit_failed']} "
              f"family_suspect={summary['sat_family_suspect']} sat_trusted={summary['sat_trusted']}")
    if unsound:
        print(f"# {len(unsound)} UNSOUND (nixie disagrees with z3 on a sat/unsat):")
        for r in unsound:
            print(f"  [{r['logic']}] {r['family']}: {r['file']}: z3={r['z3_res']} nixie={r['res']}")
    suspect = {f: c for f, c in fam_counts.items() if c["disagree"] or c["sat_invalid"]}
    if suspect:
        print(f"# {len(suspect)} family(ies) with a disagreement or invalid-model sat:")
        for f, c in sorted(suspect.items(), key=lambda kv: -kv[1]["disagree"]):
            print(f"  {f}: n={c['n']} disagree={c['disagree']} "
                  f"sat_invalid={c['sat_invalid']} sat_valid={c['sat_valid']}")
    print(f"# wrote {outdir}")


if __name__ == "__main__":
    main()
