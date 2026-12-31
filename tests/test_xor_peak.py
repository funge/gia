"""External checks for the exact-real XOR tail argument."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "experiments/sigmoid_xor/check_peak.cpp"


class XorPeakTests(unittest.TestCase):
    def test_restart_boxes_match_lean(self):
        lean = (ROOT / "XorPeakFinite.lean").read_text().split("theorem restart :")[1]
        boxes = re.findall(r"DecimalBox (?:\(-p\.(\w)\)|p\.(\w)) \(?(-?\d+)", lean)
        expected = {negative or positive: ("-" if negative else "", k)
                    for negative, positive, k in boxes}
        self.assertEqual(set(expected), set("dwbvc"))
        actual = {name: (sign, k) for name, sign, k in
                  re.findall(r"(\w) = (-?)box\((-?\d+)\.\)", CHECKER.read_text())}
        self.assertEqual(expected, actual)

    @unittest.skipUnless(shutil.which("clang++"), "external interval checker needs clang++")
    def test_external_tail(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "check_peak"
            subprocess.run(["clang++", "-std=c++20", "-O2", "-ffp-contract=off",
                            str(CHECKER), "-o", str(exe)], check=True, timeout=60)
            output = subprocess.check_output([str(exe)], text=True, timeout=120)
        self.assertIn("invariant entry passed", output)
        self.assertIn("Tail bounds passed", output)
