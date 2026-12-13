"""Check directed two-hidden-layer gradients and measure endpoint tightness."""
from fractions import Fraction as Q
import random
from statistics import median
import subprocess
import sys

import gradient_width
from check_backprop import PointWidths, is_point, reference
from check_dot import decode, multiply, reference as dot
from check_relu import affine, exact_affine, point, word


def net(x, w, b, u, d, v, c, t):
    def matrix(rows):
        return [tuple(map(word, r)) for r in rows]
    return (matrix(x), matrix(w), list(map(word, b)), matrix(u),
            list(map(word, d)), list(map(word, v)), word(c), word(t))


def cases():
    yield "fixture", net([point(2), point(-3)], [(1, 1), (0, 1), (2, -1)], [3, 1, -4],
                         [(1, 7, 2), (-2, 1, 1), (3, -4, -1), (0, 2, -1)],
                         [-3, 3, -4, 1], [-2, 3, 5, -1], 1, 2)
    yield "quadratic", net([(1, 2)], [(1,)], [0], [(1,)], [0], [1], 0, 3)
    yield "off_center", net([(1, 2)], [(1,)], [0], [(1,)], [0], [1], 0, 3.25)
    yield "floor", net([point(0.1)], [(1,)], [0], [(1,)], [0], [1], 0, 0)
    yield "duplicate", net([(1, 2)], [(1,)], [0], [(1,), (1,)], [0, 0], [1, -1], 1, 0)
    yield "lost_sign", net([(1, 2)], [(1,), (1,)], [0, 0], [(1, -1)], [0.5], [1], 0, 1)
    yield "first_touch", net([(0, 2)], [(1,)], [0], [(1,)], [1], [1], 0, 0)
    yield "second_touch", net([(1, 2)], [(1,)], [0], [(1,)], [-1], [1], 0, 0)
    yield "second_cross", net([(1, 2)], [(1,)], [0], [(1,)], [-1.5], [1], 0, 0)
    tiny, big = 2**-1074, float.fromhex("0x1.fffffffffffffp1023")
    yield "first_tiny", net([point(tiny)], [(0.5,)], [0], [(1,)], [1], [1], 0, 2)
    yield "second_tiny", net([point(tiny)], [(1,)], [0], [(0.5,)], [0], [1], 0, 2)
    yield "skip", net([point(tiny)], [(-0.5,)], [0], [(big,)], [1], [1], 1, 0)
    yield "overflow", net([point(tiny)], [(1,)], [0], [(big,)], [1], [1], 1, 0)
    yield "overflow_dw", net([point(big)], [(0,)], [1], [(1,)], [0], [1], 1, 0)
    for name, col in [("wide", [2**54, 1, -2**54]), ("narrow", [2**54, -2**54, 1])]:
        # Each second preactivation is 4. The residual is 1 in either order.
        yield name, net([point(1)], [(1,)], [0], [(a,) for a in col],
                        [4-a for a in col], [1]*3, 0, 11)
    yield "zero_input", net([], [()], [1], [(1,)], [0], [1], 1, 0)
    yield "zero_first", net([point(1)], [], [], [()], [1], [1], 1, 0)
    yield "zero_second", net([point(1)], [(1,)], [1], [], [], [], 3, 1)
    yield "reversed", net([(2, 1)], [(1,)], [0], [(1,)], [0], [1], 1, 0)
    yield "nan", net([point(1)], [(1,)], [0], [(float("nan"),)], [1], [1], 0, 0)
    yield "infinite", net([point(1)], [(1,)], [0], [(1,)], [1], [1], 0, float("inf"))
    # Keep the seeded dense networks separate from boundary regressions.
    rng = random.Random(1729)
    def vec(n):
        return [rng.uniform(-1, 1) for _ in range(n)]
    for i in range(64):
        yield f"dense{i}", net(list(map(point, vec(2))), [vec(2) for _ in range(3)],
                               vec(3), [vec(3) for _ in range(4)], vec(4), vec(4), *vec(2))


def oracle(data):
    x, w, b, u, d, v, c, t = data
    if any(decode(a) is None for a in [*b, *d, *v, c, t, *(a for row in x+w+u for a in row)]):
        return None
    box = [tuple(map(decode, pair)) for pair in x]
    if any(l > r for l, r in box):
        return None
    active, hidden = [], []
    for row, bias in zip(w, b, strict=True):
        z = affine(x, row, bias)
        lo, hi = exact_affine(box, row, bias)
        if z is None or lo <= 0 <= hi:
            return None
        active.append(lo > 0)
        hidden.append(tuple(a if decode(a) >= 0 else 0 for a in z) if lo > 0 else point(0))
    tail, _ = reference((hidden, u, d, v, c), t)
    if tail is None:
        return None
    # Each downstream row stores h weights, a bias and one output weight.
    delta = tail[len(w):-1:len(w)+2]
    assert len(delta) == len(u)
    first = []
    for j, on in enumerate(active):
        if not on:
            first.extend([point(0)]*(len(x)+1))
            continue
        db, _ = dot([(a, point(row[j])) for a, row in zip(delta, u, strict=True)])
        if db is None:
            return None
        first.extend(multiply(db, a) for a in x)
        first.append(db)
    return None if None in first else first + tail


def exact(data, x):
    """Direct real gradient at a rational point, without interval arithmetic."""
    _, w, b, u, d, v, c, t = data
    def layer(rows, biases, a):
        return [decode(bias) + sum(decode(y)*r for y, r in zip(row, a, strict=True))
                for row, bias in zip(rows, biases, strict=True)]
    z = layer(w, b, x)
    a = [max(0, r) for r in z]
    y = layer(u, d, a)
    assert all(z) and all(y)
    e = decode(c) - decode(t) + sum(decode(q)*max(0, r) for q, r in zip(v, y, strict=True))
    delta = [e*decode(q) if r > 0 else 0 for q, r in zip(v, y, strict=True)]
    result = []
    for j, r in enumerate(z):
        db = sum(decode(row[j])*q for row, q in zip(u, delta, strict=True)) if r > 0 else 0
        result.extend([*(db*s for s in x), db])
    for q, r in zip(delta, y, strict=True):
        result.extend([*(q*s for s in a), q, e*max(r, 0)])
    return result + [e]


def check(exe):
    requests = [(mode, *case) for mode in range(4) for case in cases()]
    lines = []
    for mode, _, (x, w, b, u, d, v, c, t) in requests:
        words = [mode, len(x), len(w), len(u), *(a for row in x+w for a in row),
                 *b, *(a for row in u for a in row), *d, *v, c, t]
        lines.append(" ".join(map(str, words)))
    result = subprocess.run([exe, "--two-hidden"], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    successes = denormals = 0
    seen = {}
    records = {}
    dense, boundary = PointWidths(), PointWidths()
    relative = []
    for (mode, name, data), line in zip(requests, result.stdout.splitlines(), strict=True):
        tag, out, env, status = line.split()
        assert (tag, env) == ("TWO_HIDDEN", "restored") and status in ("clean", "denormal")
        denormals += status == "denormal"
        got = None if out == "none" else [tuple(map(int, a.split(":"))) for a in out.split(",")]
        expected = oracle(data)
        assert got == expected, (mode, name, got, expected)
        if got is None:
            if mode == 0 and is_point(data[0]):
                (dense if name.startswith("dense") else boundary).record(None, None)
            continue
        successes += 1
        intervals = [tuple(map(decode, a)) for a in got]
        box = [tuple(map(decode, a)) for a in data[0]]
        for fraction in ([0] if is_point(data[0]) else [0, Q(1, 2), 1]):
            g = exact(data, [l + (r-l)*fraction for l, r in box])
            for (l, r), value in zip(intervals, g, strict=True):
                assert l <= value <= r, (mode, name, l, value, r)
        if mode == 0:
            records[name] = gradient_width.account(data, intervals, exact)
        if mode == 0 and is_point(data[0]):
            stats = dense if name.startswith("dense") else boundary
            stats.record(got, list(map(point, g)))
            if stats is dense:
                relative.extend((r-l)/abs(a) for (l, r), a in zip(intervals, g, strict=True) if a)
        seen[mode, name] = intervals
    assert seen[0, "fixture"] == list(map(point, [80, -120, 40, 0, 0, 0, 10, -15, 5,
        20, 0, 30, 10, -25, -30, 0, -45, -15, -10, *([0]*10), -5]))
    assert seen[0, "quadratic"][0] == (-4, -1)
    assert seen[0, "duplicate"][1] == (-2, 2)
    assert seen[0, "wide"][1] == (0, 4) and seen[0, "narrow"][1] == point(1)
    assert seen[0, "skip"][:2] == [point(0)]*2
    for name in ("first_tiny", "second_tiny", "zero_input", "zero_first", "zero_second"):
        assert (0, name) in seen, name
    for name in ("first_touch", "second_touch", "second_cross", "lost_sign", "overflow",
                 "overflow_dw", "nan", "reversed", "infinite"):
        assert (0, name) not in seen, name
    gradient_width.report(records)
    boundary.report("Two hidden layers, regressions")
    dense.report("Two hidden layers, dense")
    assert dense.runs == 64 and dense.total == 64*30
    relative.sort()
    print(f"Dense relative widths ({len(relative)} nonzero coefficients): "
          f"median {float(median(relative)):.3g}, "
          f"p95 {float(relative[(95*len(relative)-1)//100]):.3g}, "
          f"max {float(relative[-1]):.3g}")
    print(f"PASS two hidden layers: {len(requests)} calls, {successes} enclosures, "
          f"{len(requests)-successes} unknowns, {denormals} extra denormal flags")


if __name__ == "__main__":
    check(sys.argv[1])
