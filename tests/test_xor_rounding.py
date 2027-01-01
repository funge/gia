"""Cross-check the supplied stored states using all seven independent gradients."""

import importlib.util
import itertools
import math
import re
import sys
import unittest
from decimal import Decimal as D, localcontext
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "experiments/sigmoid_xor"
SPEC = importlib.util.spec_from_file_location("xor_check", HERE / "check.py")
xor = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(xor)


def words(name):
    source = (ROOT / "XorRounding.lean").read_text()
    fields = source.split(f"def {name} := state ⟨")[1].split("⟩")[0]
    return list(map(int, fields.split(",")))


def state(name):
    d, w, b, v, c = map(xor.decode, words(name))
    return [D.from_float(t) for t in (d, d, w, w, b, v, c)]


def terminal_box():
    """Decode the Lean endpoints in the external checker's magnitude order."""
    source = (ROOT / "XorTerminal.lean").read_text()
    bands = {name: (lo, hi) for name, lo, hi in
             re.findall(r"def ([A-Z]) : Band := ⟨(\d+),(\d+),", source)}
    return [[D.from_float(sign * xor.decode(bands[name][i]))
             for name, sign in zip("VCDBW", (-1, 1, -1, 1, -1), strict=True)]
            for i in (0, 1)]


def step(p):
    loss, *gradient = xor.aggregate(p, [(0, 0)] * 4, 1)
    return loss, [D.from_float(float(x) - float(g)/2)
                  for x, g in zip(p, gradient, strict=True)]


class RoundingTests(unittest.TestCase):
    def test_seed(self):
        seed = (ROOT / "XorLongSeeds.lean").read_text().split("def seed18 :")[1]
        expected = list(map(int, seed.split("⟨")[-1].split("⟩")[0].split(",")))
        cpp = (HERE / "rounding.cpp").read_text().split("V seed()")[1].split("}")[0]
        v, c, d, b, w = map(int, re.findall(r"(\d{18,})ull", cpp))
        self.assertEqual([d, w, b, v, c], expected)

    def test_two_steps(self):
        n = 32654634628
        with localcontext() as ctx:
            ctx.prec = 90
            left, turn, right = map(state, ("left", "turn", "right"))
            a, b = step(left)
            c, d = step(turn)
            e, _ = step(right)
            self.assertEqual(b, turn)
            self.assertEqual(d, right)
            self.assertLess(e, c)
            self.assertLess(c, a)
            self.assertLess(n*c, (n-1)*a)
            self.assertTrue(D("3.43e-16") < (n+1)*e - n*c < D("3.44e-16"))

            # Only the two direct weights lose a spacing of motion. Repeating
            # the previous displacement would have kept the score falling.
            repeat = [2*y-x for x, y in zip(left, turn)]
            self.assertEqual(repeat[2:], right[2:])
            for x, y in zip(repeat[:2], right[:2]):
                self.assertEqual(y-x, D.from_float(math.ulp(float(y))))
            self.assertLess((n+1)*step(repeat)[0], n*c)

    def test_terminal_widths_and_updates(self):
        with localcontext() as ctx:
            ctx.prec = 90
            lo, hi = terminal_box()
            widths = [(y-x)/D.from_float(math.ulp(float(x))) for x, y in zip(lo, hi)]
            self.assertEqual(widths, [430920, 355018, 471010, 496856, 72045])
            self.assertEqual(sum(widths[:3]), 484879744195107 - 484879742938159)
            for corner, expected in ((lo, [-1, -1, 0, 0, 0, -1, 1]), (hi, [0] * 7)):
                v, c, d, bias, w = corner
                p = [-d, -d, -w, -w, bias, -v, c]
                _, q = step(p)
                ticks = [(y-x)/D.from_float(math.ulp(float(x))) for x, y in zip(p, q)]
                self.assertEqual(ticks, expected)

    def test_fixed_corner(self):
        with localcontext() as ctx:
            ctx.prec = 90
            p = state("corner")
            loss, q = step(p)
            self.assertEqual(q, p)
            self.assertTrue(D("3.20440e-14") < loss < D("3.20441e-14"))


def check_log(path):
    """Optional long run. Link the external word dump to the Lean inputs."""
    lines = Path(path).read_text().splitlines()
    test = unittest.TestCase()
    for i, name in enumerate(("left", "turn", "right"), 1):
        test.assertEqual(list(map(int, lines[i].split())), words(name))
    test.assertIn("First rise after the peak from 32654634628,", lines[4])
    test.assertIn("Reached 8000000000000 ", lines[5])
    test.assertIn("Permanent overtaking", lines[-1])
    early, late = map(int, re.findall(r"\d+", lines[6]))
    test.assertTrue(199525817000000 <= early <= late <= 199525819000000)

    def box(label):
        row, = (s for s in lines if s.startswith(label))
        return [D.from_float(float(x)) for x in row.split()[2:]]

    lo, hi = box("Box lower"), box("Box upper")
    start, end, a, b = re.fullmatch(
        r"First fixed state between (\d+) and (\d+), L in \[(.*),(.*)\]", lines[-2]).groups()
    a, b = (D.from_float(float(s)) for s in (a, b))
    first, last = map(int, re.findall(r"\d+", lines[-1]))
    with localcontext() as ctx:
        ctx.prec = 90
        if hi[0] == -state("corner")[5]:
            v, c, d, bias, w = hi
            test.assertEqual([-d, -d, -w, -w, bias, -v, c], state("corner"))
        else:
            test.assertEqual([lo, hi], terminal_box())
            # Compare the fine run to every published event bracket.
            rows = [row for row in (HERE / "ROUNDING.md").read_text().splitlines()
                    if row.startswith("| First ")]
            expected = [tuple(int(k.replace(",", "")) for k in row.split("|")[2:4])
                        for row in rows]
            missed = {name: (int(low), int(high)) for name, low, high in
                      re.findall(r"First unchanged (.) from >= (\d+), upper .*? (\d+)$",
                                 "\n".join(lines), re.MULTILINE)}
            test.assertEqual(missed["v"][0], int(start))
            test.assertEqual(expected, [(32654634628, 32654634628), missed["w"], missed["b"],
                                        (early, late), missed["c"], missed["d"],
                                        (int(start), int(end)), (first, last)])
        budget = sum((y-x)/D.from_float(math.ulp(float(x))) for x, y in zip(lo[:3], hi[:3]))
        test.assertEqual(int(end) - int(start), budget)
        test.assertLess(int(end)*b, D("17.340253848763"))
        test.assertLessEqual(first, int(D("17.340253848763")/b)+1)
        test.assertGreaterEqual(last, int(D("17.340253848766")/a)+1)
        for v, c, d, bias, w in itertools.product(*zip(lo, hi)):
            loss, q = step([-d, -d, -w, -w, bias, -v, c])
            test.assertTrue(a <= loss <= b)
            test.assertEqual(q[0], q[1])
            test.assertEqual(q[2], q[3])
            for x, y, top in zip((v, c, d, bias, w), (-q[5], q[6], -q[0], q[4], -q[2]), hi):
                test.assertTrue(x <= y <= top)
                test.assertLessEqual(y-x, D.from_float(math.ulp(float(x))))
            test.assertEqual((q[4], -q[2]), (bias, w))
    print("Matched the three Lean states and checked all 32 terminal corners.")


if __name__ == "__main__":
    if len(sys.argv) == 2 and not sys.argv[1].startswith("-"):
        check_log(sys.argv.pop())
    unittest.main()
