"""Unit checks for bench_diff.py: the seed list, an arm's environment, the
cross-arm analysis, and both run paths end to end.

The end-to-end checks need neither the SMT-LIB corpus nor z3: the sample and
the repo root are pointed at a temporary directory, and the solver is a script
whose verdict is a function of the seed – unseeded and even seeds `unsat`, odd
seeds `sat` – which is exactly the shape the seeded differential exists to
catch: one cell, two verdicts. The sample is three cells, two z3 says `sat`
(`odd_a`, `odd_b`) and one `unsat` (`even_c`), so the unseeded arm agrees once
and an odd arm twice: two arms a baseline can tell apart.

Run: python3 -m unittest discover -s bench/differential -p 'test_*.py'
"""
import contextlib
import importlib.util
import io
import json
import os
import stat
import sys
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("bd", HERE / "bench_diff.py")
bd = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bd)

FAKE_SOLVER = f'''#!{sys.executable}
import os, sys, time
text = open(sys.argv[-1]).read()
seen = os.environ.get("FAKE_SEEN")
if seen:
    with open(seen, "a") as f:
        f.write(os.environ.get("{bd.SEED_VAR}", "<unset>") + "\\n")
if "slow" in text:
    time.sleep(30)
if "abort" in text:
    print("unsat", flush=True)   # a verdict beside the crash: must not hide it
    os.abort()
seed = os.environ.get("{bd.SEED_VAR}")
print("sat" if seed is not None and int(seed) % 2 else "unsat")
'''

CELLS = {"odd_a.smt2": ("(assert true)", "sat"),
         "odd_b.smt2": ("(assert true)", "sat"),
         "even_c.smt2": ("(assert false)", "unsat")}


def sample_file(path, cells):
    path.write_text(json.dumps({"instances": [
        {"path": f"corpus/{name}", "logic": "QF_LIA", "z3_res": z3, "z3_s": 0.05}
        for name, (_, z3) in cells.items()]}))
    return path


class SeedList(unittest.TestCase):
    def test_ranges_and_lists(self):
        self.assertEqual(bd.parse_seeds("1-10"), list(range(1, 11)))
        self.assertEqual(bd.parse_seeds("1,2,5"), [1, 2, 5])
        self.assertEqual(bd.parse_seeds("1-3 7"), [1, 2, 3, 7])
        self.assertEqual(bd.parse_seeds(" 2 , 2 ,3 "), [2, 3], "duplicates collapse, in order")
        self.assertEqual(bd.parse_seeds(""), [])
        self.assertEqual(bd.parse_seeds("none"), [])
        self.assertEqual(bd.parse_seeds(str(2 ** 64 - 1)), [2 ** 64 - 1])

    def test_refuses_what_is_not_a_seed(self):
        for text in ["0", "1-0", "3-1", "x", "1;", "1-", "-5", "1.5", str(2 ** 64)]:
            with self.subTest(text=text), self.assertRaises(SystemExit) as cm:
                bd.parse_seeds(text)
            self.assertNotEqual(cm.exception.code, 0)


class CellsFile(unittest.TestCase):
    INSTS = [{"path": f"corpus/{n}", "logic": "QF_LIA", "z3_res": z} for n, z in CELLS.items()]

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.f = Path(tmp.name) / "cells.txt"

    def test_selects_in_sample_order_and_skips_comments(self):
        self.f.write_text("# the sat cells\ncorpus/even_c.smt2\n\n  corpus/odd_a.smt2  # first\n")
        got = bd.select_cells(self.INSTS, self.f)
        self.assertEqual([it["path"] for it in got], ["corpus/odd_a.smt2", "corpus/even_c.smt2"],
                         "sample order, not file order")

    def test_a_cell_outside_the_sample_is_refused(self):
        self.f.write_text("corpus/odd_a.smt2\ncorpus/elsewhere.smt2\n")
        with self.assertRaises(SystemExit) as cm:
            bd.select_cells(self.INSTS, self.f)
        self.assertIn("not in the pinned sample", str(cm.exception.code))

    def test_an_empty_file_is_refused(self):
        self.f.write_text("# nothing\n\n")
        with self.assertRaises(SystemExit):
            bd.select_cells(self.INSTS, self.f)

    def test_end_to_end_the_summary_counts_the_selected_cells_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "corpus").mkdir()
            for name, (text, _) in CELLS.items():
                (root / "corpus" / name).write_text(text)
            fake = root / "fake-nixie"
            fake.write_text(FAKE_SOLVER)
            fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
            sample = sample_file(root / "selected.json", CELLS)
            cells = root / "cells.txt"
            cells.write_text("corpus/even_c.smt2\n")
            with mock.patch.object(bd, "SAMPLE", sample), mock.patch.object(bd, "REPO", root), \
                    mock.patch.object(sys, "argv", ["bench_diff.py", "--bin", str(fake), "--out", str(root / "out"),
                                                    "--cells", str(cells)]), contextlib.redirect_stdout(io.StringIO()):
                try:
                    bd.main()
                except SystemExit as e:
                    code = e.code
            self.assertEqual(code, 0, "one cell, an even-c answer: unsat, as z3 says")
            self.assertEqual(json.loads((root / "out" / "summary.json").read_text())["n"], 1)


class ArmEnvironment(unittest.TestCase):
    def test_the_unseeded_arm_is_unseeded_whatever_the_shell_holds(self):
        with mock.patch.dict(os.environ, {bd.SEED_VAR: "5"}):
            self.assertNotIn(bd.SEED_VAR, bd.arm_env(None))
            self.assertEqual(bd.arm_env(3)[bd.SEED_VAR], "3")
            self.assertEqual(bd.arm_env(None).get("PATH"), os.environ.get("PATH"),
                             "the rest of the environment is the caller's")

    def test_names(self):
        self.assertEqual([bd.arm_name(s) for s in [None, 1, 10]], ["none", "1", "10"])


def row(path, res, z3, seed=None, model_status=None):
    return {"path": path, "logic": "QF_X", "family": "QF_X/f", "res": res, "z3_res": z3,
            "s": 0.1, "model_status": model_status, "seed": seed, "family_suspect": False,
            "soundness_bad": res in bd.DECISIVE and z3 in bd.DECISIVE and res != z3}


class CrossArms(unittest.TestCase):
    def test_a_cell_two_arms_decide_differently_is_a_split_with_no_oracle(self):
        arms = [(None, [row("open", "sat", "unknown"), row("both", "sat", "sat"), row("cap", "timeout", "sat")], {}),
                (1, [row("open", "unsat", "unknown"), row("both", "sat", "sat"), row("cap", "sat", "sat")], {})]
        c = bd._cross_seed(arms)
        self.assertEqual(c["disagree_z3"], [], "z3 is open on the split cell: nothing to disagree with")
        self.assertEqual(c["split_cells"], {"open": {"none": "sat", "1": "unsat"}})
        self.assertEqual((c["pairs"], c["decisive"]), (6, 5))
        self.assertEqual((c["decided_by_any"], c["never_decided"]), (3, []))
        self.assertEqual(c["decided_by_k_arms"], {"1": 1, "2": 2})

    def test_a_disagreement_is_listed_with_its_arm_and_z3s_verdict(self):
        arms = [(None, [row("a", "unsat", "sat")], {}), (1, [row("a", "sat", "sat")], {})]
        c = bd._cross_seed(arms)
        self.assertEqual(c["disagree_z3"],
                         [{"path": "a", "logic": "QF_X", "arm": "none", "res": "unsat", "z3_res": "sat"}])
        self.assertEqual(c["split_cells"], {"a": {"none": "unsat", "1": "sat"}})

    def test_the_unseeded_arm_against_the_seeds(self):
        arms = [(None, [row("seed_only", "timeout", "sat"), row("none_only", "unsat", "unsat"),
                        row("neither", "timeout", "unsat")], {}),
                (1, [row("seed_only", "sat", "sat"), row("none_only", "timeout", "unsat"),
                     row("neither", "timeout", "unsat")], {})]
        self.assertEqual(bd._cross_seed(arms)["unseeded"],
                         {"decided": 1, "left_undecided_that_a_seed_decides": ["seed_only"],
                          "only_the_unseeded_arm_decides": ["none_only"]})
        self.assertNotIn("unseeded", bd._cross_seed(arms[1:]), "no unseeded arm, no comparison")

    def test_model_counts_are_over_every_arm(self):
        arms = [(None, [row("a", "sat", "sat", model_status="valid")], {}),
                (1, [row("a", "sat", "sat", model_status="invalid"),
                     row("b", "sat", "sat", model_status="emit_failed")], {})]
        c = bd._cross_seed(arms)
        self.assertEqual((c["models_valid"], c["model_invalid"], c["emit_failed"]),
                         (1, [{"path": "a", "arm": "1"}], 1))

    def test_summary_takes_the_seed_from_the_rows_for_a_duck_typed_args(self):
        class A:  # revalidate.py's stand-in: three attributes, no `seed`
            label = "revalidate"; timeout = 10.0; validate_models = True
        s = bd._summary([row("a", "sat", "sat", seed=7, model_status="valid")], A(), {})
        self.assertEqual((s["seed"], s["trusted_total"]), (7, 1))
        self.assertEqual(bd._summary([], A(), {})["seed"], None)


class EndToEnd(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(mock.patch.stopall)
        root = Path(tmp.name)
        (root / "corpus").mkdir()
        for name, (text, _) in CELLS.items():
            (root / "corpus" / name).write_text(text)
        self.root = root
        self.sample = sample_file(root / "selected.json", CELLS)
        self.fake = root / "fake-nixie"
        self.fake.write_text(FAKE_SOLVER)
        self.fake.chmod(self.fake.stat().st_mode | stat.S_IXUSR)
        self.seen = root / "seen"
        mock.patch.object(bd, "SAMPLE", self.sample).start()
        mock.patch.object(bd, "REPO", root).start()
        mock.patch.dict(os.environ, {bd.SEED_VAR: "9", "FAKE_SEEN": str(self.seen)}).start()

    def run_main(self, *argv):
        """Runs `main` with the fake solver; returns (exit code, what it printed)."""
        out = self.root / "out"
        printed = io.StringIO()
        with mock.patch.object(sys, "argv", ["bench_diff.py", "--bin", str(self.fake), "--out", str(out), *argv]), \
                contextlib.redirect_stdout(printed):
            try:
                bd.main()
            except SystemExit as e:
                return e.code, printed.getvalue()
        return 0, printed.getvalue()

    def seeds_seen(self):
        return self.seen.read_text().split()

    def load(self, name):
        return json.loads((self.root / "out" / name).read_text())

    def test_a_split_fails_the_seeded_run_and_is_reported(self):
        code, printed = self.run_main("--seeds", "1", "--jobs", "2")
        self.assertEqual(code, 1)
        self.assertIn("# ACROSS ARMS  (2 arms: none, 1)", printed)
        self.assertIn("cells with two decisive verdicts across arms: 3", printed)
        self.assertIn("TWO VERDICTS  {'none': 'unsat', '1': 'sat'}  corpus/odd_a.smt2", printed)
        self.assertIn("DISAGREES  arm none: unsat (z3 sat)  corpus/odd_a.smt2", printed)
        c = self.load("seeds.json")
        self.assertEqual(c["seeds"], ["none", "1"])
        self.assertEqual(set(c["split_cells"]), {f"corpus/{n}" for n in CELLS}, "every cell, two verdicts")
        self.assertEqual(c["split_cells"]["corpus/odd_a.smt2"], {"none": "unsat", "1": "sat"})
        self.assertEqual([(w["path"], w["arm"], w["res"], w["z3_res"]) for w in c["disagree_z3"]],
                         [("corpus/even_c.smt2", "1", "sat", "unsat"),
                          ("corpus/odd_a.smt2", "none", "unsat", "sat"),
                          ("corpus/odd_b.smt2", "none", "unsat", "sat")])
        self.assertEqual((c["arms"]["1"]["seed"], c["arms"]["none"]["seed"]), (1, None))
        self.assertEqual((c["arms"]["1"]["agree_z3"], c["arms"]["none"]["agree_z3"]), (2, 1))
        for arm in ("none", "1"):
            for name in ("results.jsonl", "summary.json", "unsound.json", "families.json"):
                self.assertTrue((self.root / "out" / f"seed_{arm}" / name).exists(), f"seed_{arm}/{name}")
        self.assertFalse((self.root / "out" / "summary.json").exists(), "no one arm is the run")
        self.assertEqual(self.seeds_seen(), ["<unset>"] * 3 + ["1"] * 3,
                         "the unseeded arm first, three cells each; the shell's 9 never reached a child")

    def test_a_split_on_a_cell_z3_left_open_fails_the_run_by_itself(self):
        text = "(declare-const p Bool) (assert (or p (not p)))"
        (self.root / "corpus" / "open_d.smt2").write_text(text)
        sample_file(self.sample, {"open_d.smt2": (text, "unknown")})
        code, printed = self.run_main("--seeds", "1")
        self.assertEqual(code, 1, "no oracle decided the cell; the two arms did, differently")
        self.assertIn("decisive verdicts disagreeing with z3: 0", printed)
        self.assertIn("cells with two decisive verdicts across arms: 1", printed)
        c = self.load("seeds.json")
        self.assertEqual((c["disagree_z3"], c["split_cells"]), ([], {"corpus/open_d.smt2": {"none": "unsat", "1": "sat"}}))

    def test_seeds_that_agree_pass(self):
        sample_file(self.sample, {"even_c.smt2": CELLS["even_c.smt2"]})
        self.assertEqual(self.run_main("--seeds", "2,4")[0], 0, "even seeds answer unsat, as z3 does")
        c = self.load("seeds.json")
        self.assertEqual((c["seeds"], c["split_cells"], c["disagree_z3"]), (["none", "2", "4"], {}, []))

    def test_the_single_arm_keeps_its_layout_and_exit(self):
        self.assertEqual(self.run_main()[0], 1, "unseeded answers unsat where z3 says sat")
        for name in ("results.jsonl", "summary.json", "unsound.json", "families.json"):
            self.assertTrue((self.root / "out" / name).exists(), name)
        self.assertFalse((self.root / "out" / "seeds.json").exists())
        s = self.load("summary.json")
        self.assertEqual((s["seed"], s["agree_z3"], s["disagree_soundness"]), (None, 1, 2))
        self.assertEqual(self.seeds_seen(), ["<unset>"] * 3)

    def test_a_timeout_is_not_a_soundness_failure(self):
        (self.root / "corpus" / "odd_a.smt2").write_text("; slow cell\n(assert true)")
        sample_file(self.sample, {"odd_a.smt2": CELLS["odd_a.smt2"], "even_c.smt2": CELLS["even_c.smt2"]})
        self.assertEqual(self.run_main("--timeout", "0.5", "--jobs", "2")[0], 0)
        results = [json.loads(l) for l in (self.root / "out" / "results.jsonl").read_text().splitlines()]
        self.assertEqual(sorted(r["res"] for r in results), ["timeout", "unsat"])
        self.assertEqual(self.load("summary.json")["timeout_or_unknown"], 1)

    def test_a_crash_is_a_crash_whatever_it_printed_and_fails_the_run(self):
        (self.root / "corpus" / "even_c.smt2").write_text("; abort cell\n(assert false)")
        code, printed = self.run_main()
        self.assertEqual(code, 1, "a crash is not an undecided cell")
        results = [json.loads(l) for l in (self.root / "out" / "results.jsonl").read_text().splitlines()]
        self.assertEqual(sorted(r["res"] for r in results), ["crash", "unsat", "unsat"])
        crashed = [r for r in results if r["res"] == "crash"][0]
        self.assertNotEqual(crashed["rc"], 0)
        s = self.load("summary.json")
        self.assertEqual((s["crash"], s["timeout_or_unknown"], s["solved"]), (1, 0, 2))
        self.assertIn("*CRASH*", printed)
        self.assertEqual(self.run_main("--seeds", "1")[0], 1, "and the seeded run with it")
        self.assertEqual(self.load("seeds.json")["crash"], 2)

    def test_the_baseline_names_a_new_crash(self):
        self.run_main("--out", str(self.root / "base"))
        (self.root / "corpus" / "even_c.smt2").write_text("; abort cell\n(assert false)")
        code, printed = self.run_main("--baseline", str(self.root / "base" / "summary.json"))
        self.assertEqual(code, 2)
        self.assertIn("crashes: 0 -> 1", printed)

    def test_a_crash_counted_by_parse_status(self):
        self.assertEqual(bd.parse_status("unsat\n", -6, 0.2, 10), "crash")
        self.assertEqual(bd.parse_status("", 134, 0.2, 10), "crash")
        self.assertEqual(bd.parse_status("", 1, 0.2, 10), "crash")
        self.assertEqual(bd.parse_status("unknown\n", 0, 0.2, 10), "unknown")
        self.assertEqual(bd.parse_status("", 124, 10.0, 10), "timeout")
        self.assertEqual(bd.parse_status("sat\n", 0, 0.2, 10), "sat")

    def test_the_baseline_is_compared_with_the_arm_of_its_own_seed(self):
        self.run_main("--seeds", "1")            # unseeded arm: 1 agree, 2 wrong; arm 1: 2 agree, 1 wrong
        base = self.root / "base.json"
        def against(summary):
            base.write_text(json.dumps(summary))
            return self.run_main("--seeds", "1", "--baseline", str(base))[0]
        self.assertEqual(against({"agree_z3": 2, "disagree_soundness": 2}), 2,
                         "a summary without `seed` is an unseeded run, and the unseeded arm agrees 1 < 2")
        self.assertEqual(against({"agree_z3": 2, "disagree_soundness": 1, "seed": 1}), 1,
                         "arm 1 is asked, and matches: no regression; the split still fails the run")
        self.assertEqual(against({"agree_z3": 3, "disagree_soundness": 1, "seed": 1}), 2,
                         "arm 1 is the one asked: 2 < 3")
        self.assertEqual(against({"agree_z3": 99, "disagree_soundness": 0, "seed": 7}), 1,
                         "no arm for its seed: no check, and the soundness exit stands")
        base.write_text(json.dumps({"agree_z3": 2, "disagree_soundness": 2}))
        self.assertEqual(self.run_main("--baseline", str(base))[0], 2, "the single arm, as before")

    def test_the_model_check_runs_under_the_arms_seed(self):
        seen = []
        args = Namespace(bin=str(self.fake), label="x", timeout=30.0, jobs=2, extra="-q",
                         validate_models=True, z3="z3")
        caps = []
        def recorder(z3_bin, nixie_bin, nixie_extra, path, orig_text, timeout, env=None):
            seen.append(None if env is None else env.get(bd.SEED_VAR))
            caps.append(timeout)
            return "valid", "recorded"
        with mock.patch.object(bd, "validate_model", recorder), contextlib.redirect_stdout(io.StringIO()):
            rows, summary = bd.run_arm(args, [str(self.fake), "-q"], json.loads(self.sample.read_text())["instances"],
                                       1, self.root / "arm1")
        self.assertEqual(seen, ["1"] * 3, "every sat is re-run under the arm's seed")
        self.assertEqual(caps, [30.0] * 3, "and under the cap the verdict run got, not a short one")
        self.assertTrue(all(r["seed"] == 1 for r in rows))
        self.assertEqual((summary["sat_model_valid"], summary["sat_family_suspect"], summary["sat_trusted"]),
                         (3, 3, 0), "one wrong sat makes the family suspect, and none of its sats trusted")


if __name__ == "__main__":
    unittest.main()
