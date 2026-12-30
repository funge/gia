"""Independent Decimal cross-checks of the Figure 3 Lean executable."""

import itertools
import math
from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path
import struct
import subprocess


ROOT = Path(__file__).resolve().parents[2]
PAIRS = ("00", "01", "10", "11")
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


def differences(p, objective):
    step = D("1e-30")

    def loss(i, shift):
        q = list(p)
        q[i] += shift
        return objective(q)

    for i in range(len(p)):
        yield (loss(i, step)-loss(i, -step)) / (2*step)


def decode(word):
    return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]


def parameters(name):
    return [D(s) if name == "decimal" else D.from_float(float(s)) for s in PRINTED]


def intervals(words, tight, count=8):
    bounds = [tuple(map(decode, w.split(":"))) for w in words]
    assert len(bounds) == count
    for lo, hi in bounds:
        assert math.isfinite(lo) and math.isfinite(hi) and lo <= hi
        if tight:
            assert lo == hi or math.nextafter(lo, math.inf) == hi
    return bounds


def check(lines):
    expected = set(itertools.product(("decimal", "binary64"), ("point", "box"), PAIRS))
    points = {}
    print("Parameters   Input   Prediction   Hidden bias grad   Output bias grad")
    for row in lines:
        name, kind, pair, *words = row.split()
        expected.remove((name, kind, pair))
        p = parameters(name)
        u, v = map(D, pair)
        target = D(u != v)
        bounds = intervals(words, kind == "point")
        if kind == "point":
            points[name, pair] = bounds
            ref = values(p, u, v, target)
            diffs = differences(p, lambda q: (values(q, u, v, target)[0]-target)**2 / 2)
            for g, fd in zip(ref[1:], diffs, strict=True):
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
    changed = sum(a != b for pair in PAIRS
                  for a, b in zip(points["decimal", pair], points["binary64", pair], strict=True))
    print(f"Rounding parameters to binary64 changes {changed} of 32 point intervals.")
    print("Passed 64 tight point intervals, 56 finite differences and 64 box intervals (9 samples each).")
    return points


def aggregate(p, shifts, divisor):
    total = [D(0)] * 8
    for pair, (a, b) in zip(PAIRS, shifts, strict=True):
        u, v = map(D, pair)
        target = D(u != v)
        out, *grad = values(p, u + D(a)/32, v + D(b)/32, target)
        row = [(out-target)**2 / 2, *grad]
        total = [x+y for x, y in zip(total, row, strict=True)]
    return [x/divisor for x in total]


def compare_widths(points, name, bounds):
    # Exact sums of the four already-rounded per-example endpoints.
    ratios = []
    for i, (lo, hi) in enumerate(bounds[1:], start=1):
        rows = [points[name, pair][i] for pair in PAIRS]
        width = sum(Fraction(u)-Fraction(l) for l, u in rows)
        assert lo < hi
        ratios.append(width/(Fraction(hi)-Fraction(lo)))
    assert ratios[0] == ratios[1] == ratios[-1] == 8
    print("Sum of individual widths / batch width", *ratios)


def check_batch(lines, points):
    expected = set(itertools.product(("decimal", "binary64"), ("point", "box"), ("sum", "mean")))
    for row in lines:
        name, kind, reduction, *words = row.split()
        expected.remove((name, kind, reduction))
        p = parameters(name)
        bounds = intervals(words, kind == "point")
        divisor = 1 if reduction == "sum" else 4
        if kind == "point":
            samples = [[(0, 0)]*4]
        else:
            # Vary the eight input coordinates independently at the corners.
            samples = itertools.product(tuple(itertools.product((-1, 1), repeat=2)), repeat=4)
        for shifts in samples:
            ref = aggregate(p, shifts, divisor)
            for i, (val, (lo, hi)) in enumerate(zip(ref, bounds, strict=True)):
                assert D.from_float(lo) <= val <= D.from_float(hi), (row, i, val, shifts)
        if kind == "point":
            diffs = differences(p, lambda q: aggregate(q, [(0, 0)]*4, divisor)[0])
            for g, fd in zip(ref[1:], diffs, strict=True):
                assert abs(g-fd) < D("1e-50"), (name, reduction, g, fd)
            length = sum(x*x for x in ref[1:]).sqrt()
            assert D("0.012287572") < divisor*length < D("0.012287573")
            print(f"{name} {reduction}   loss {ref[0]:.12f}   gradient length {length:.12f}")
            print("Gradient:", " ".join(f"{x:+.12f}" for x in ref[1:]))
            if divisor == 1:
                compare_widths(points, name, bounds)
    assert not expected, expected
    print("Passed 32 tight batch intervals, 28 finite differences and 32 box intervals (256 corners each).")


def check_losses(row, name, old, new):
    label, *words = row.split()
    assert label == name and new < old
    for x, (lo, hi) in zip((old, new, old-new), intervals(words, True, 3), strict=True):
        assert D.from_float(lo) <= x <= D.from_float(hi), (name, lo, x, hi)


def check_updates(lines, stored, grad, step, ties):
    assert len(lines) == 7
    updated = []
    for i, row in enumerate(lines):
        tag, index, *words = row.split()
        assert tag == "parameter" and int(index) == i
        p, g, half, result = map(decode, words)
        assert p == float(stored[i]) and g == float(grad[i])
        assert D.from_float(half)*2 == D.from_float(g)
        assert result == p-half
        # Detect exact subtraction ties independently, using dyadic fractions.
        x = Fraction(p) - Fraction(half)
        r = Fraction(result)
        if x != r:
            other = math.nextafter(result, math.inf if x > r else -math.inf)
            if 2*x == r + Fraction(other):
                assert int(words[-1]) % 2 == 0
                ties.append((step, i))
        updated.append(D.from_float(result))
    return updated


def transition(lines, states, step, ties):
    assert len(lines) == 9
    stored = states["binary64"]
    shifts = [(0, 0)] * 4
    _, *grad = aggregate(stored, shifts, 1)
    updated = check_updates(lines[:7], stored, grad, step, ties)
    for name, row in zip(("decimal", "binary64"), lines[7:], strict=True):
        p = states[name]
        old, *grad = aggregate(p, shifts, 1)
        q = ([v-d/2 for v, d in zip(p, grad, strict=True)]
             if name == "decimal" else updated)
        new = aggregate(q, shifts, 1)[0]
        check_losses(row, name, old, new)
        for pair in PAIRS:
            u, v = map(D, pair)
            t = D(u != v)
            before = abs(values(p, u, v, t)[0]-t)
            after = abs(values(q, u, v, t)[0]-t)
            assert (after > before if pair == "11" and step <= 71 else after < before)
            if pair == "11":
                initial = values(parameters(name), u, v, t)[0]
                assert (after > initial if step < 346 else after < initial)
        states[name] = q


def training_loss(p):
    return aggregate(p, [(0, 0)]*4, 1)[0]


def check_bounds(row, reference):
    tag, *pairs = row.split()
    assert tag == "bounds"
    widths = []
    for pair, value in zip(pairs, reference, strict=True):
        lo, hi = map(Fraction, pair.split(":"))
        assert lo <= Fraction(value) <= hi, (pair, value)
        widths.append(float(hi-lo))
    return widths[0], max(widths[1:])


def check_training(lines, steps):
    stride = 11 if steps > 10 else 10
    assert len(lines) == stride*steps+2
    names = ("decimal", "binary64")
    states = {name: parameters(name) for name in names}
    gaps = []
    retries = []
    ties = []
    print("Step   Exact-real loss        Binary64 model loss    Degree   Bits")
    for i in range(steps):
        header, *data = lines[stride*i:stride*(i+1)]
        tag, index, degree, bits = header.split()
        assert tag == "step" and int(index) == i+1
        if steps == 10000:
            assert (degree, bits) == ("12", "128")
        elif (degree, bits) != ("17", "72"):
            assert (degree, bits) == ("19", "88")
            retries.append(i+1)
        transition(data[:9], states, i+1, ties)
        a, b = [training_loss(states[name]) for name in names]
        gaps.append(abs(a-b))
        assert gaps[-1] < D("5e-17")
        if steps > 10:
            loss_width, param_width = check_bounds(data[9], [a, *states["decimal"]])
        if (i+1) % (steps//10) == 0:
            print(f"{i+1:4}   {a:.18f}   {b:.18f}   {degree:>6}   {bits:>4}")
            if steps > 10:
                diff = max(abs(x-y) for x, y in zip(*states.values(), strict=True))
                print(f"Loss width {loss_width:.6e}, max parameter width {param_width:.6e}, "
                      f"max parameter difference {diff:.6e}")
    if steps != 10000:
        assert [k for k in retries if k <= 100] == ([12, 23, 25, 32, 83, 91, 94] if steps >= 100 else [])
    expected = [(77, 5), (380, 6), (1450, 4), (2836, 0), (2836, 1)]
    assert ties == [(k, i) for k, i in expected if k <= steps]
    if steps == 10000:
        assert D("2e-18") < a-b < D("4e-18")
        assert loss_width < 1e-30
        print(f"Exact ties {ties}")
    if steps == 1000:
        assert len(retries) == 194
        assert D("1e-17") < b-a < D("3e-17")
        assert loss_width < 2e-27
        print(f"Precision retries {len(retries)}, exact ties {ties}")
    print(f"Largest observed loss gap {max(gaps):.9e} at step {gaps.index(max(gaps))+1}")
    for name, row in zip(names, lines[-2:], strict=True):
        old = training_loss(parameters(name))
        new = training_loss(states[name])
        check_losses(row, name, old, new)
        if steps == 1000:
            assert D("0.570616") < (old-new)/old < D("0.570617")
        if steps == 10000:
            assert D("0.935034") < (old-new)/old < D("0.935035")
        print(f"{name} loss decrease {old-new:.20f} ({100*(old-new)/old:.9f}%)")
        pred = [values(states[name], D(u), D(v), D(u != v))[0] for u, v in PAIRS]
        print("Predictions", *(f"{y:.9f}" for y in pred))
    print(f"Passed {7*steps} binary64 updates, both trajectories and all cumulative intervals.")


if __name__ == "__main__":
    cmd = ["lake", "env", "lean", "--run", "experiments/sigmoid_xor/Main.lean"]
    with localcontext() as context:
        context.prec = 100
        points = check(subprocess.check_output(cmd, cwd=ROOT, text=True).splitlines())
        check_batch(subprocess.check_output([*cmd, "batch"], cwd=ROOT, text=True).splitlines(), points)
        one = subprocess.check_output([*cmd, "step"], cwd=ROOT, text=True).splitlines()
        training = subprocess.check_output([*cmd, "train"], cwd=ROOT, text=True).splitlines()
        assert training[1:10] == one
        check_training(training, 10)
        long_run = subprocess.check_output([*cmd, "train", "100"], cwd=ROOT, text=True).splitlines()
        for i in range(10):
            assert long_run[11*i:11*i+10] == training[10*i:10*i+10]
        check_training(long_run, 100)

        thousand = subprocess.check_output([*cmd, "train", "1000"], cwd=ROOT, text=True).splitlines()
        # Both paths give identical words over the common prefix. The higher
        # precision used from step zero changes the raw rational bounds.
        for i in range(100):
            assert thousand[11*i:11*i+10] == long_run[11*i:11*i+10]
        check_training(thousand, 1000)

        # The first grid boxes are narrower than the error of a 100-digit reference.
        context.prec = 130
        full = subprocess.check_output([*cmd, "train", "10000"], cwd=ROOT, text=True).splitlines()
        for i in range(1000):
            assert full[11*i+1:11*i+10] == thousand[11*i+1:11*i+10]
        check_training(full, 10000)
