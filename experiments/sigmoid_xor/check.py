"""Independent Decimal cross-checks of the Figure 3 Lean executable."""

import itertools
import math
from decimal import Decimal as D, localcontext
from pathlib import Path
import struct
import subprocess


ROOT = Path(__file__).resolve().parents[2]
PRINTED = ("-4.2", "-4.2", "-6.4", "-6.4", "2.2", "-9.4", "6.3")


def sigmoid(z):
    return 1 / (1 + (-z).exp())


def values(p, x, y, t):
    d1, d2, w1, w2, b, v, c = p
    a = sigmoid(w1*x + w2*y + b)
    out = sigmoid(d1*x + d2*y + v*a + c)
    delta = (out-t)*out*(1-out)
    hidden = delta*v*a*(1-a)
    return out, delta*x, delta*y, hidden*x, hidden*y, hidden, delta*a, delta


def differences(p, x, y, t):
    step = D("1e-30")

    def loss(i, shift):
        q = list(p)
        q[i] += shift
        return (values(q, x, y, t)[0]-t)**2 / 2

    for i in range(len(p)):
        yield (loss(i, step)-loss(i, -step)) / (2*step)


def decode(word):
    return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]


def check(lines):
    expected = set(itertools.product(("decimal", "binary64"), ("point", "box"),
                                     ("00", "01", "10", "11")))
    points = {}
    print("Parameters   Input   Prediction   Hidden bias grad   Output bias grad")
    for row in lines:
        name, kind, pair, *words = row.split()
        expected.remove((name, kind, pair))
        p = [D(s) if name == "decimal" else D.from_float(float(s)) for s in PRINTED]
        u, v = map(D, pair)
        target = D(u != v)
        bounds = [tuple(map(decode, w.split(":"))) for w in words]
        assert len(bounds) == 8
        for lo, hi in bounds:
            assert math.isfinite(lo) and math.isfinite(hi) and lo <= hi
            if kind == "point":
                assert lo == hi or math.nextafter(lo, math.inf) == hi
        if kind == "point":
            points[name, pair] = bounds
            ref = values(p, u, v, target)
            for g, fd in zip(ref[1:], differences(p, u, v, target), strict=True):
                assert abs(g-fd) < D("1e-50"), (name, pair, g, fd)
            print(f"{name:11}  {pair}      {ref[0]:.9f}   {ref[5]:+16.10f}   {ref[7]:+16.10f}")
        else:
            lo, hi = bounds[0]
            assert (hi < 0.25 if u == v else lo > 0.75)
            assert (bounds[5][1] < 0 < bounds[7][0] if u == v
                    else bounds[7][1] < 0 < bounds[5][0])
        shifts = (0,) if kind == "point" else (-1, 0, 1)
        for a, b in itertools.product(shifts, repeat=2):
            ref = values(p, u+D(a)/32, v+D(b)/32, target)
            for i, (val, (lo, hi)) in enumerate(zip(ref, bounds, strict=True)):
                assert D.from_float(lo) <= val <= D.from_float(hi), (row, a, b, i, val)
    assert not expected, expected
    changed = sum(a != b for pair in ("00", "01", "10", "11")
                  for a, b in zip(points["decimal", pair], points["binary64", pair], strict=True))
    print(f"Rounding parameters to binary64 changes {changed} of 32 point intervals.")
    print("Passed 64 tight point intervals, 56 finite differences and 64 box intervals (9 samples each).")


if __name__ == "__main__":
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "experiments/sigmoid_xor/Main.lean"],
        cwd=ROOT, text=True)
    with localcontext() as context:
        context.prec = 100
        check(output.splitlines())
