"""Unit checks for bench/perf_gate/seed_summary.awk: the cross-seed report of
the paired instruction probes, over a synthetic (cell, pass) table.

The table is what `smt_probe_ab.sh` and `paired_instructions.sh` record:
  cell <TAB> pass <TAB> base instructions <TAB> cand instructions <TAB> flag
with flag ok, shift or mismatch. Every number the report prints is computed
here by hand first, so a change to the awk that moves one is caught.

Run: python3 -m unittest discover -s bench/perf_gate -p 'test_*.py'
"""
import math
import subprocess
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def report(lines, **what):
    """`what` is what the probes pass with -v: same, base_moved, cand_moved."""
    args = [a for k, v in what.items() for a in ("-v", f"{k}={v}")]
    r = subprocess.run(["awk", *args, "-f", str(HERE / "seed_summary.awk")], input="\n".join(lines) + "\n",
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(r.stderr)
    return r.stdout


def line(cell, pas, base, cand, flag="ok"):
    return f"{cell}\t{pas}\t{base}\t{cand}\t{flag}"


class Report(unittest.TestCase):
    def setUp(self):
        # four passes; three cells with a ratio each; pass d has one pair fewer
        self.lines = [
            line("c1.smt2", "none", 1000, 1000), line("c1.smt2", "7919", 1000, 900),
            line("c1.smt2", "a", 1000, 1100), line("c1.smt2", "b", 1000, 1200),
            line("c2.smt2", "none", 2000, 2000), line("c2.smt2", "7919", 2000, 2000),
            line("c2.smt2", "a", 2000, 2000), line("c2.smt2", "b", 2000, 2020),
            line("c3.smt2", "none", 4000, 4000), line("c3.smt2", "7919", 4000, 4000),
            line("c3.smt2", "a", 4000, 3960),
        ]
        self.out = report(self.lines)

    def row(self, prefix):
        return next(l for l in self.out.splitlines() if l.startswith(prefix))

    def pass_row(self, pas):
        return [l for l in self.out.splitlines() if l.split() and l.split()[0] == pas][0].split()

    def test_per_pass_geomean_and_pair_count(self):
        self.assertEqual(self.pass_row("none"), ["none", "1.0000", "3", "0", "0", "0"])
        self.assertEqual(self.pass_row("7919")[1], f"{0.9 ** (1 / 3):.4f}")          # 0.9, 1, 1
        self.assertEqual(self.pass_row("a")[1:3], [f"{(1.1 * 0.99) ** (1 / 3):.4f}", "3"])
        self.assertEqual(self.pass_row("b")[1:3], [f"{(1.2 * 1.01) ** (1 / 2):.4f}", "2"])  # c3 has no pair in b
        self.assertIn("=== across 4 passes", self.out)

    def test_the_distribution_of_the_per_pass_geomeans(self):
        g = [1.0, 0.9 ** (1 / 3), (1.1 * 0.99) ** (1 / 3), (1.2 * 1.01) ** (1 / 2)]
        s = sorted(g)
        median = math.sqrt(s[1] * s[2])
        self.assertIn(f"per-pass geomean: min {s[0]:.4f} (7919)  median {median:.4f}  max {s[3]:.4f} (b)", self.out)
        over = math.exp(sum(map(math.log, g)) / 4)
        pooled = math.exp(sum(map(math.log, [1, .9, 1.1, 1.2, 1, 1, 1, 1.01, 1, 1, .99])) / 11)
        self.assertIn(f"geometric mean over passes {over:.4f};  over every pair {pooled:.4f} (11 pairs)", self.out)
        self.assertNotEqual(f"{over:.4f}", f"{pooled:.4f}", "pass b lost a pair, so the two must part")

    def test_per_cell_widest_spread_first_with_the_extreme_passes(self):
        rows = [l for l in self.out.splitlines() if l.split() and l.split()[0] in ("c1", "c2", "c3")]
        self.assertEqual([r.split()[0] for r in rows], ["c1", "c3", "c2"],
                         "c3's 1/0.99 is a hair wider than c2's 1.01/1")
        c1 = rows[0].split()
        self.assertEqual(c1[1:3], ["4", f"{math.exp(sum(map(math.log, [1, .9, 1.1, 1.2])) / 4):.4f}"])
        self.assertIn("0.9000 (7919    )", rows[0])
        self.assertIn("1.2000 (b       )", rows[0])
        self.assertIn(f"{1.2 / 0.9:.3f}", rows[0])
        self.assertEqual(rows[2].split()[1], "4")

    def test_the_two_lists(self):
        self.assertIn("differ by more than 5%: c1(0.900-1.200)\n", self.out)
        self.assertIn("cells with no valid pair under some pass: none", self.out)

    def test_a_cell_a_pass_leaves_without_a_pair_is_listed_not_dropped(self):
        out = report(self.lines + [line("c4.smt2", "none", 500, 500), line("c4.smt2", "7919", 0, 0),
                                   line("c4.smt2", "a", 0, 0)])
        r = next(l for l in out.splitlines() if l.split()[:2] == ["7919", f"{0.9 ** (1 / 3):.4f}"])
        self.assertEqual(r.split()[2:], ["3", "0", "1", "0"], "c4 is the missing pair of pass 7919")
        self.assertIn("cells with no valid pair under some pass: \n  c4: 7919 a", out)
        c4 = next(l for l in out.splitlines() if l.split() and l.split()[0] == "c4")
        self.assertEqual(c4.split()[1:3], ["1", "1.0000"])
        self.assertIn("1.0000 (none    )   1.0000 (none    )", c4)

    def test_a_shift_is_priced_and_counted_and_a_mismatch_is_not_a_pair(self):
        out = report([line("c2.smt2", "none", 2000, 2000, "shift"),
                      line("c2.smt2", "7919", 2000, 1800, "shift"),
                      line("c1.smt2", "none", 1000, 1000, "mismatch"),
                      line("c1.smt2", "7919", 1000, 1000, "mismatch")])
        self.assertEqual([l.split() for l in out.splitlines() if l.split() and l.split()[0] in ("none", "7919")][0][1:],
                         ["1.0000", "1", "1", "0", "1"])
        self.assertEqual([l.split() for l in out.splitlines() if l.split() and l.split()[0] in ("none", "7919")][1][1:],
                         ["0.9000", "1", "1", "0", "1"])
        self.assertEqual(next(l for l in out.splitlines() if l.split() and l.split()[0] == "c1").split()[1:3], ["0", "n/a"])
        c1 = next(l for l in out.splitlines() if l.startswith("c1"))
        self.assertEqual(c1.split()[-2:], ["0", "2"], "no shift, two mismatches")
        self.assertIn("cells with no valid pair under some pass: none", out,
                      "a mismatch is reported as one, not as a missing pair")

    STILL = [line("c1.smt2", p, 1000, 817) for p in ("none", "7919", "15838")] \
          + [line("c2.smt2", p, 1000, 954) for p in ("none", "7919", "15838")]

    STILL = [line("c1.smt2", p, 1000, 817) for p in ("none", "7919", "15838")] \
          + [line("c2.smt2", p, 1000, 954) for p in ("none", "7919", "15838")]

    STILL = [line("c1.smt2", p, 1000, 817) for p in ("none", "7919", "15838")] \
          + [line("c2.smt2", p, 1000, 954) for p in ("none", "7919", "15838")]

    def said(self, out, *fragments):
        """each fragment is one line of the report's tail"""
        tail = out.split("cells with no valid pair under some pass")[1].splitlines()
        for f in fragments:
            self.assertIn(f, tail)

    def test_fed_ratios_alone_the_symptom_is_said(self):
        self.said(report(self.STILL), "EVERY PASS GIVES THE SAME RATIO on all 2 cells.",
                  "one pass measured 3 times.")
        self.assertNotIn("EVERY PASS GIVES THE SAME RATIO", self.out, "c1 moves here")
        self.assertNotIn("EVERY PASS GIVES THE SAME RATIO", report([line("c1.smt2", "none", 1000, 817)]),
                         "one pass is not a claim about seeds")

    def test_an_arm_whose_counters_never_moved_is_named(self):
        self.said(report(self.STILL, same=0, base_moved=0, cand_moved=0),
                  "NEITHER ARM'S COUNTERS MOVED UNDER ANY SEED: neither reads the row here.",
                  "This is one pass measured 3 times, not a distribution.")
        self.said(report(self.STILL, same=0, base_moved=0, cand_moved=1),
                  "THE BASELINE'S COUNTERS DID NOT MOVE UNDER ANY SEED: it does not read the row, or no cell here draws from it.")
        self.said(report(self.STILL, same=0, base_moved=1, cand_moved=0),
                  "THE CANDIDATE'S COUNTERS DID NOT MOVE UNDER ANY SEED: it does not read the row, or no cell here draws from it.")
        # a moving candidate against a still baseline: the ratios differ per pass, and it is still said
        self.said(report(self.lines, same=0, base_moved=0, cand_moved=1),
                  "Pair against a binary that has the seed row.")
        both = report(self.STILL, same=0, base_moved=1, cand_moved=1)
        self.said(both, "Both arms moved with the seed, and the ratio is the same to four decimals on every pass:")
        self.assertNotIn("DID NOT MOVE", both)
        self.assertNotIn("MOVED", report(self.lines, same=0, base_moved=1, cand_moved=1), "a spread: nothing to say")
        self.assertNotIn("MOVED", report(self.STILL, same=1), "one binary in both arms is the floor, not a finding")
        self.assertNotIn("SAME RATIO", report(self.STILL, same=1))

    def test_no_pair_at_all(self):
        self.assertIn("no valid pair in any pass", report([line("L/c.smt2", "none", 0, 0)]))


if __name__ == "__main__":
    unittest.main()
