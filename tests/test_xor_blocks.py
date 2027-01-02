"""Check the proposal format and independently sample the Lean block fixtures."""

import importlib.util
import re
import struct
import unittest
from decimal import Decimal as D, localcontext
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def load(name):
    path = ROOT / "experiments/sigmoid_xor" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


emit = load("emit_blocks")
xor = load("check")


class BlockTests(unittest.TestCase):
    def test_merge_preserves_breaks(self):
        a = (1,) * 5
        b = (4,) * 5
        c = (6,) * 5
        d = (8,) * 5
        records = [emit.Row(0, 3, a, b, a), emit.Row(3, 2, b, c, a),
                   emit.Row(5, 1, c, d, (2,) * 5), emit.Row(9, 1, c, d, None)]
        self.assertEqual(emit.coalesce(records),
                         [[emit.Row(0, 5, a, c, a), records[2]], [records[3]]])

    def test_reject_malformed_links(self):
        row, = emit.rows(["block 3 2 10 10 10 10 10 12 12 12 12 12"])
        for index in (4, 5):
            with self.assertRaises(ValueError):
                emit.coalesce([row, row._replace(index=index)])
        with self.assertRaises(ValueError):
            list(emit.rows(["block 3 2 10 10 10 10 10 12 12 12 12 13"]))
        with self.assertRaises(ValueError):
            emit.render([[row]])

    def test_sample_signed_words(self):
        source = (ROOT / "XorBlockReplay.lean").read_text()
        points = {name: list(map(int, data.split(","))) for name, data in
                  re.findall(r"def (\w+) : Point := ⟨([^⟩]+)⟩", source)}
        blocks = {name: (int(n), list(map(int, data.split(",")))) for name, n, data in
                  re.findall(r"def (\w+) : Block := ⟨(\d+),⟨([^⟩]+)⟩⟩", source)}
        p = points["early"]
        with localcontext() as ctx:
            ctx.prec = 90
            for name in ("before", "after", "billion"):
                if name == "billion":
                    p = points["late"]
                n, ticks = blocks[name]
                for j in (0, n//2, n-1):
                    with self.subTest(block=name, offset=j):
                        self.compare_step(p, ticks, j)
                p = [x+n*k for x, k in zip(p, ticks, strict=True)]
                if name != "before":
                    self.assertEqual(p, points["later" if name == "after" else "eightTrillion"])

    def test_short_runs(self):
        source = (ROOT / "XorShortRuns.lean").read_text()
        points = {name: list(map(int, data.split(","))) for name, data in
                  re.findall(r"def (\w+) : Point := ⟨([^⟩]+)⟩", source)}
        seeds = (ROOT / "XorLongSeeds.lean").read_text().split("def seed18 :")[1]
        points["prefixStart"] = list(map(int, re.search(r"⟨([0-9,]+)⟩", seeds)[1].split(",")))
        for name, count in (("prefix", 128), ("mixed", 128), ("middle", 128), ("rapid", 512)):
            with self.subTest(name=name), localcontext() as ctx:
                ctx.prec = 90
                p = points[name+"Start"]
                increments = []
                for _ in range(count):
                    raw = self.step(p)
                    self.assertEqual(raw[0], raw[1])
                    self.assertEqual(raw[2], raw[3])
                    q = [raw[0], raw[2], *raw[4:]]
                    increments.append(tuple(y-x for x, y in zip(p, q, strict=True)))
                    p = q
                self.assertEqual(p, points[name+"End"])
                changes = sum(a != b for a, b in zip(increments, increments[1:]))
                self.assertEqual(changes, 489 if name == "rapid" else count-1)

    def test_quadratic_continuation(self):
        short = (ROOT / "XorShortRuns.lean").read_text()
        quad = (ROOT / "XorQuadraticRuns.lean").read_text()
        words = re.search(r"def prefixEnd : Point := ⟨([^⟩]+)⟩", short)[1]
        endpoint = re.search(r"def stop : Point := ⟨([^⟩]+)⟩", quad)[1]
        p = list(map(int, words.split(",")))
        with localcontext() as ctx:
            ctx.prec = 90
            for _ in range(100128, 101024):
                raw = self.step(p)
                self.assertEqual(raw[0], raw[1])
                self.assertEqual(raw[2], raw[3])
                p = [raw[0], raw[2], *raw[4:]]
        self.assertEqual(p, list(map(int, endpoint.split(","))))

    def compare_step(self, p, ticks, j):
        words = [x+j*k for x, k in zip(p, ticks, strict=True)]
        raw = self.step(words)
        d, w, b, v, c = [x+k for x, k in zip(words, ticks, strict=True)]
        self.assertEqual(raw, [d, d, w, w, b, v, c])

    @staticmethod
    def step(words):
        d, w, b, v, c = (D.from_float(xor.decode(x)) for x in words)
        params = [d, d, w, w, b, v, c]
        _, *g = xor.aggregate(params, [(0, 0)] * 4, 1)
        updated = [float(x)-float(y)/2 for x, y in zip(params, g, strict=True)]
        return [int.from_bytes(struct.pack(">d", x), "big") for x in updated]


if __name__ == "__main__":
    unittest.main()
