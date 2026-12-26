"""Raw-word oracle and continuous range checks for the shared-line client."""
from fractions import Fraction as Q
from functools import lru_cache
import random
import subprocess
import sys

from check_backprop import product
from check_dot import SIGN, add, decode, multiply
from check_relu import affine, exact_affine, point, word
from check_two_hidden import cases, exact, net
from gradient_width import extrema, inside, outward, width


class Unknown(Exception):
    pass


def require(a):
    if a is None:
        raise Unknown
    return a


def sub(a, b):
    return require(add(a, (b[1] ^ SIGN, b[0] ^ SIGN)))


@lru_cache(None)
def mul(a, b):
    return require(multiply(a, b))


def factors(data, side, axis=None):
    """Propagate directed endpoint words and independently certify each mask."""
    x, w, b, u, d, v, c, t = data

    def layer(inputs, rows, biases):
        box = [tuple(map(decode, pair)) for pair in inputs]
        masks, activations = [], []
        for row, bias in zip(rows, biases, strict=True):
            z = require(affine(inputs, row, bias))
            lo, hi = exact_affine(box, row, bias)
            if lo <= 0 <= hi:
                raise Unknown
            masks.append(lo > 0)
            activations.append(tuple(a if decode(a) >= 0 else 0 for a in z)
                               if lo > 0 else point(0))
        return masks, activations

    inputs = [point(pair[side]) if axis is None or i == axis else pair
              for i, pair in enumerate(x)]
    first, a = layer(inputs, w, b)
    second, z = layer(a, u, d)
    error = sub(require(affine(z, v, c)), point(t))
    delta = [mul(point(q), error) if on else point(0)
             for q, on in zip(v, second, strict=True)]
    one = point(word(1))
    result = []
    for j, on in enumerate(first):
        db = require(affine(delta, [row[j] for row in u], 0)) if on else point(0)
        result.extend((db, pair) for pair in inputs + [one])
    for db, act in zip(delta, z, strict=True):
        result.extend((db, pair) for pair in a + [one])
        result.append((error, act))
    return first + second, result + [(error, one)]


def select(a, b, lower):
    return a if (decode(a) <= decode(b)) == lower else b


def hull(a, b):
    return select(a[0], b[0], True), select(a[1], b[1], False)


def midpoint(a, b):
    half = point(word(0.5))
    return require(add(mul(half, a), mul(half, b)))


def chord(a, b, c, d):
    correction = mul(mul(sub(b, a), sub(d, c)), (0, word(0.25)))
    return hull(sub(mul(a, c), correction), sub(mul(b, d), correction))


def levels(left, right, depth):
    (a, c), (b, d) = left, right
    if any(all(decode(w) == 0 for w in pair) for pair in (a+b, c+d)):
        yield from [point(0)]*(depth+1)
        return
    accepted = mul(hull(a, b), hull(c, d))
    yield accepted
    cells = [(a, b, c, d)]
    for level in range(depth):
        if level:
            children = []
            for a, b, c, d in cells:
                p, q = midpoint(a, b), midpoint(c, d)
                children.extend([(a, p, c, q), (p, b, q, d)])
            cells = children
        try:
            bounds = [chord(*cell) for cell in cells]
            # Preserve the selector's signed-zero tie policy.
            lo, hi = bounds[0]
            for pair in bounds[1:]:
                lo, hi = hull((lo, hi), pair)
            accepted = select(accepted[0], lo, False), select(accepted[1], hi, True)
        except Unknown:
            pass  # Drop the entire failed level.
        yield accepted


def oracle(data, depth):
    x, w, b, u, d, v, c, t = data
    if any(decode(a) is None for a in [*b, *d, *v, c, t, *(a for row in x+w+u for a in row)]):
        return None
    try:
        p, left = factors(data, 0)
        q, right = factors(data, 1)
        if p != q:
            return None
        return list(zip(*(list(levels(a, b, depth))
                          for a, b in zip(left, right, strict=True)), strict=True))
    except Unknown:
        return None


def examples():
    for name, data in cases():
        if not name.startswith("dense"):
            yield name, data
    yield "cross", net([(-1, 2)], [(1,)], [0], [(1,)], [1], [1], 0, 0)
    yield "opposite", net([(1, 2), (2, 1)], [(1, 1)], [0], [(1,)], [0], [1], 0, 2)
    yield "stall", net([(0.1, 0.9)], [(1,)], [0], [(1,)], [0], [1], 0, 1)
    # The first curvature subtraction overflows. The half cells are usable.
    yield "retry", net([(-2**1023, 2**1023)], [(2**-1024,)], [1], [(1,)], [0], [1], 0, 1)
    rng = random.Random(3109)
    for i in range(8):
        def vec(n):
            return [rng.uniform(-0.5, 0.5) for _ in range(n)]
        yield f"line{i}", net([vec(2), vec(2)], [vec(2), vec(2)], [1, 1],
                              [vec(2), vec(2)], [2, 2], vec(2), *vec(2))


def exact_factors(data, x, g):
    """Read deltas from the exact bias gradients. No directed operations here."""
    _, w, b, u, d, *_ = data

    def layer(inputs, weights, biases):
        return [max(Q(0), exact_affine(list(map(point, inputs)), row, bias)[0])
                for row, bias in zip(weights, biases, strict=True)]

    a = layer(x, w, b)
    z = layer(a, u, d)
    offset = 0
    result = []
    for _ in a:
        db = g[offset+len(x)]
        result.extend((db, t) for t in [*x, Q(1)])
        offset += len(x)+1
    for act in z:
        db = g[offset+len(a)]
        result.extend((db, t) for t in [*a, Q(1)])
        result.append((g[-1], act))
        offset += len(a)+2
    return result + [(g[-1], Q(1))]


def rational_levels(left, right, depth):
    """Compute all cell endpoints directly from the original rational line."""
    (a, c), (b, d) = left, right
    lo, hi = product((a, b), (c, d))
    yield lo, hi
    for level in range(depth):
        n = 2**level
        values = [((n-i)*a + i*b)*((n-i)*c + i*d) / Q(n*n) for i in range(n+1)]
        gap = (b-a)*(d-c) / Q(4*n*n)
        lo = max(lo, min(values) - max(0, gap))
        hi = min(hi, max(values) - min(0, gap))
        yield lo, hi


def references(data, depth):
    line = [tuple(map(decode, pair)) for pair in data[0]]
    xs = [[a + (b-a)*t for a, b in line] for t in (0, Q(1, 2), 1)]
    samples = [exact(data, x) for x in xs]
    truth = [extrema(*triple) for triple in zip(*samples, strict=True)]
    ends = [exact_factors(data, xs[i], samples[i]) for i in (0, 2)]
    levels = list(zip(*(rational_levels(a, b, depth) for a, b in zip(*ends, strict=True)),
                      strict=True))
    return truth, levels


def check(exe):
    depth = 4
    requests, lines, expected, truth, rational = [], [], {}, {}, {}
    for name, data in examples():
        expected[name] = oracle(data, depth)
        if expected[name] is not None:
            truth[name], rational[name] = references(data, depth)
        x, w, b, u, d, v, c, t = data
        for level in range(depth+1):
            for mode in range(4):
                words = [mode, len(x), len(w), len(u), level, *(a for row in x+w for a in row),
                         *b, *(a for row in u for a in row), *d, *v, c, t]
                requests.append((name, level, mode))
                lines.append(" ".join(map(str, words)))
    result = subprocess.run([exe, "--refine"], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    seen = {}
    successes = denormals = 0
    for key, line in zip(requests, result.stdout.splitlines(), strict=True):
        name, level, mode = key
        tag, out, env, status = line.split()
        assert (tag, env) == ("REFINE", "restored") and status in ("clean", "denormal")
        denormals += status == "denormal"
        got = None if out == "none" else tuple(tuple(map(int, a.split(":"))) for a in out.split(","))
        want = None if expected[name] is None else expected[name][level]
        assert got == want, (key, got, want)
        if got is None:
            continue
        successes += 1
        intervals = [tuple(map(decode, pair)) for pair in got]
        for i, (r, exact_range) in enumerate(zip(intervals, truth[name], strict=True)):
            reference = rational[name][level][i]
            assert inside(exact_range, reference) and inside(reference, r), (key, i, r, reference, exact_range)
            if level:
                assert inside(r, seen[name, level-1][i]), (key, i)
        if mode == 0:
            seen[name, level] = intervals
    assert set(expected) - set(truth) == {
        "cross", "first_touch", "second_touch", "second_cross", "nan", "infinite",
        "overflow", "overflow_dw"}
    assert seen["quadratic", 1][0] == (Q(-9, 4), -2)
    assert [width(seen["off_center", i][0]) for i in range(depth+1)] == [
        Q(13, 4), Q(1, 2), Q(7, 16), Q(25, 64), Q(25, 64)]
    assert seen["duplicate", 0][1] == point(0)
    assert seen["lost_sign", 0][-1] == point(Q(-1, 2))
    assert seen["opposite", 0][-1] == point(1)
    assert seen["stall", 1][0] == seen["stall", depth][0] != outward(truth["stall"][0])
    assert seen["wide", depth][1] == (0, 4)
    assert seen["floor", depth][0] == outward(truth["floor"][0])
    assert seen["retry", 0][0] == seen["retry", 1][0] == (-2**1022, 2**1022)
    assert seen["retry", 2][0] == (-2**1020, 2**1022)
    print(f"PASS shared-line refinement: {len(requests)} calls, {successes} enclosures, "
          f"{len(requests)-successes} unknowns across four caller modes, {denormals} extra denormal flags")
    for level in range(depth+1):
        pairs = [(r, a, ref) for name in truth if name.startswith("line")
                 for r, a, ref in zip(seen[name, level], truth[name], rational[name][level], strict=True)]
        tight = sum(r == outward(a) for r, a, _ in pairs)
        excess = sum(width(ref)-width(a) for _, a, ref in pairs)
        extra = sum(width(r)-width(ref) for r, _, ref in pairs)
        tighter = sum(width(r) < width(prev) for name in truth if name.startswith("line")
                      for r, prev in zip(seen[name, level], seen[name, 0], strict=True))
        print(f"Depth {level}: {tighter} narrower than baseline, {tight}/{len(pairs)} tightest seeded line coefficients, "
              f"rational excess {float(excess):.6g}, additional binary64 width {float(extra):.6g}")


if __name__ == "__main__":
    check(sys.argv[1])
