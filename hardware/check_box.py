"""Check the compiled box traversal against raw words and exact continuous extrema."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import random
import subprocess
import sys

from check_adaptive import decoded
from check_refinement import Unknown, decode, hull, midpoint, point, select, sub, word
from check_two_hidden import cases, exact, net, oracle
from gradient_width import extrema, inside


def continuous(data):
    """Small fixtures only. Enumerate edges independently of the refinement tree."""
    x, w, b, u, d, *_ = data
    box = list(map(decoded, x))

    def layer(rows, biases, a):
        return [decode(bias) + sum(decode(q)*r for q, r in zip(row, a, strict=True))
                for row, bias in zip(rows, biases, strict=True)]

    # Each layer is affine once the preceding masks are fixed.
    masks = set()
    for p in product(*box):
        z = layer(w, b, p)
        y = layer(u, d, [max(0, q) for q in z])
        assert all(z) and all(y)
        masks.add(tuple(q > 0 for q in z+y))
    assert len(masks) == 1
    if not x:
        return list(map(point, exact(data, ())))

    # Each coefficient is a product of two affine functions. In a face of
    # dimension >= 2, move along a line preserving one factor. The other
    # varies affinely, so either extremum can be attained on the boundary.
    edges = []
    for i, (a, b) in enumerate(box):
        for rest in product(*(box[:i]+box[i+1:])):
            samples = [exact(data, rest[:i]+(v,)+rest[i:]) for v in (a, (a+b)/2, b)]
            edges.append([extrema(*map(Q, values)) for values in zip(*samples, strict=True)])
    return [(min(lo for lo, _ in col), max(hi for _, hi in col))
            for col in zip(*edges, strict=True)]


def guidance(data):
    """Independent rational path enumeration at the all-low corner."""
    x, w, b, u, d, v, c, t = data
    if any(decode(a) is None for a in [*b, *d, *v, c, t, *(a for row in x+w+u for a in row)]):
        return None
    z = [decode(bias) + sum(decode(weight)*decode(pair[0])
                            for weight, pair in zip(row, x, strict=True))
         for row, bias in zip(w, b, strict=True)]
    y = [decode(bias) + sum(decode(weight)*max(0, val)
                            for weight, val in zip(row, z, strict=True))
         for row, bias in zip(u, d, strict=True)]
    paths = [[decode(v[l])*decode(u[l][j])*decode(w[j][i])
              for l in range(len(u)) if y[l] > 0
              for j in range(len(w)) if z[j] > 0] for i in range(len(x))]
    return [int(sum(col) > 0) for col in paths], [sum(map(abs, col)) for col in paths]


def split(box, hint):
    best, priority = None, (0, 0)
    for i, (a, b) in enumerate(box):
        if decode(a) >= decode(b):
            continue
        try:
            m = midpoint(point(a), point(b))
        except Unknown:
            continue
        v = next((q for q in m if decode(a) < decode(q) < decode(b)), None)
        if v is None:
            continue
        children = (box[:i]+((a, v),)+box[i+1:], box[:i]+((v, b),)+box[i+1:])
        if hint is None:
            try:
                rank = (decode(sub(point(b), point(a))[1]), 0)
            except Unknown:
                return children
        else:
            width = decode(b)-decode(a)
            rank = (width*hint[1][i], width)
        if rank > priority:
            best, priority = children, rank
    return best


def reference(data, guided):
    hint = guidance(data) if guided else None
    x, *params = data

    @lru_cache(None)
    def run(box):
        return oracle((list(box), *params))

    @lru_cache(None)
    def assess(box):
        base = run(box)
        if base is None:
            return None
        samples = [base]
        sides = [[0]*len(box), [1]*len(box)]
        if len(box) >= 2:
            sides.extend([[1-i%2 for i in range(len(box))], [i%2 for i in range(len(box))]])
        if hint is not None and hint[0] not in sides:
            sides.extend([hint[0], [1-j for j in hint[0]]])
        for side in sides:
            sample = run(tuple(point(pair[j]) for pair, j in zip(box, side, strict=True)))
            if sample is not None:
                samples.append(sample)
        return [(pair, min(decode(h) for _, h in col), max(decode(l) for l, _ in col))
                for pair, col in zip(base, zip(*samples, strict=True), strict=True)]

    def ok(cell, eps):
        (a, b), upper, lower = cell
        return upper-decode(a) <= eps and decode(b)-lower <= eps

    @lru_cache(None)
    def walk(box, cap, eps):
        parent = assess(box)
        if not cap or (parent and all(ok(cell, eps) for cell in parent)):
            return parent
        children = split(box, hint)
        if children is None:
            return parent
        left, right = (walk(child, cap-1, eps) for child in children)
        if left is None or right is None:
            return parent
        result = []
        for i, (l, r) in enumerate(zip(left, right, strict=True)):
            a, b = hull(l[0], r[0])
            upper, lower = min(l[1], r[1]), max(l[2], r[2])
            if parent:
                (p, q), u, v = parent[i]
                a, b = select(p, a, False), select(q, b, True)
                upper, lower = min(u, upper), max(v, lower)
            result.append(((a, b), upper, lower))
        return result

    def expected(raw, cap):
        eps = decode(raw)
        if eps is None or eps < 0 or any(decode(a) is None or decode(b) is None
                                       or decode(a) > decode(b) for a, b in x):
            return None
        table = walk(tuple(x), cap, eps)
        return table and [(cell[0], ok(cell, eps)) for cell in table]

    return expected


def fixtures():
    square = [(1, 2)]*2
    for name, bias, target in [('square', 2, 2), ('edge', 2, 2.5), ('kink', 0.5, 2)]:
        yield name, net(square, [(1, -1)], [bias], [(1,)], [0], [1], 0, target)
    yield 'recover', net(square, [(1, 1)]*2, [0, 0], [(1, -1)], [1.5], [1], 0, 0)
    yield 'cube', net([(0.1, 0.4), (-1, 2), (-1, 0)], [(1, -1, 0.3), (0.1, 0, -2)],
                      [3, 1], [(1, -0.2), (-1, -1)], [1, -1], [0.3, -1], 1, 2)
    yield 'adjacent', net([(2**-1074, 2**-1073)], [(1,)], [0], [(1,)], [0], [1], 0, 0)
    big = float.fromhex("0x1.fffffffffffffp1023")
    # The first width overflows, although the gradient itself stays finite.
    yield 'width_overflow', net([(-big, big), (1, 2)], [(0, 1)], [0], [(1,)], [0], [1], 0, 1.5)
    yield 'thin', net([(2**-1074, 2**-1073), (1, 2)], [(0, 1)], [0], [(1,)], [0], [1], 0, 3)
    yield 'four', net([(-1, 1)]*4, [(1, -1, -1, 1)], [5], [(1,)], [0], [1], 0, 5)
    # The wide input is absent from the residual but appears in dW.
    strip = [(-64, 64), (1, 2)]
    yield 'strip', net(strip, [(0, 1)], [0], [(1,)], [0], [1], 0, 3)
    yield 'cancel', net(strip, [(0, 1)]*2, [0, 0], [(1, -1)], [0.75], [1], 0, 0)
    # Inactive paths would reverse the useful corner or dominate the split.
    yield 'inactive', net([(-1, 1)]*4, [(1, -1, -1, 1), (100, 0, 0, 0)],
                          [5, -101], [(1, -1), (-100, 0)], [0, -1], [1, 1], 0, 5)
    rng = random.Random(1729)

    def row():
        return [rng.uniform(-1, 1) for _ in range(3)]

    # Unequal widths and dense, signed paths with fixed active masks.
    for i in range(8):
        yield f"seed{i}", net([(-a, a) for a in (1, 0.25, 0.0625)],
                              [row() for _ in range(3)], [2]*3, [row(), row()],
                              [11, 11], [0.5, -0.5], 0, 1)
    for name, data in cases():
        if name.startswith('dense'):
            break
        yield name, data


def check(exe, guided):
    lines, requests, expected, truth = [], [], {}, {}
    for name, data in fixtures():
        ref = reference(data, guided)
        x, w, b, u, d, v, c, t = data
        tolerances = [0, 0.25, 32] if len(x) >= 2 else [0]
        if name == 'square':
            tolerances.extend([-1, float('nan'), float('inf')])
        for tol in map(word, tolerances):
            for cap in range(5):
                key = name, tol, cap
                expected[key] = ref(tol, cap)
                if expected[key] and name not in truth:
                    truth[name] = continuous(data)
                for mode in range(4):
                    words = [mode, len(x), len(w), len(u), cap, tol,
                             *(a for row in x+w for a in row), *b,
                             *(a for row in u for a in row), *d, *v, c, t]
                    lines.append(" ".join(map(str, words)))
                    requests.append((key, mode))
    arg, label = ("--box-guided", "GUIDED_BOX") if guided else ("--box", "BOX")
    result = subprocess.run([exe, arg], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    successes = complete = 0
    costs = {}
    for (key, mode), line in zip(requests, result.stdout.splitlines(), strict=True):
        name, raw, cap = key
        tag, out, env, status, count, flags = line.split()
        assert (tag, env) == (label, "restored") and status in ("clean", "denormal")
        assert costs.setdefault(key, int(count)) == int(count)
        prev = expected.get((name, raw, cap-1))
        if out == "none":
            assert flags == "-" and expected[key] is None and prev is None, (key, mode)
            continue
        pairs = [tuple(map(int, a.split(":"))) for a in out.split(",")]
        got = list(zip(pairs, (b == "1" for b in flags), strict=True))
        assert set(flags) <= {"0", "1"} and got == expected[key], (key, mode, got, expected[key])
        successes += 1
        complete += "0" not in flags
        for i, ((pair, ok), true) in enumerate(zip(got, truth[name], strict=True)):
            lo, hi = decoded(pair)
            assert inside(true, (lo, hi)), (key, i, true)
            if ok:
                assert max(true[0]-lo, hi-true[1]) <= decode(raw), (key, i, true)
            if prev:
                assert inside((lo, hi), decoded(prev[i][0])), (key, i)

    assert truth["square"][-1] == (-1, 1) and expected["square", 0, 0][-1][1]
    assert truth["square"][0] == (-1, 2) and truth["edge"][0] == (Q(-25, 16), 1)
    assert decoded(expected["square", 0, 0][0][0]) == (-2, 2)
    assert decoded(expected["square", 0, 1][0][0]) == (Q(-3, 2), 2)
    assert expected["recover", 0, 1] is None and expected["recover", 0, 2]
    assert expected["kink", 0, 4] is None
    assert expected["width_overflow", 0, 4] and expected["thin", 0, 4]
    for name in ("four", "inactive"):
        assert truth[name][-1] == (-4, 4)
        for cap in range(5):
            assert expected[name, 0, cap][-1][1] == guided
    assert (expected["cancel", 0, 1] is not None) == guided
    assert all(ok for _, ok in expected["strip", word(0.25), 3]) == guided
    assert costs["square", word(32), 4] < costs["square", 0, 4]
    print(f"PASS {label} refinement: {len(lines)} requests across four modes, {successes} enclosures, "
          f"{complete} fully certified, {len(lines)-successes} unknowns")
    for name in ["strip", "four", "cube"]:
        for tol in [0, 0.25, 32]:
            key = name, word(tol), 4
            rows = expected[key]
            gaps = [max(t[0]-decode(p[0]), decode(p[1])-t[1])
                    for (p, _), t in zip(rows, truth[name], strict=True)]
            print(f"{name} cap 4, tolerance {tol}: {sum(ok for _, ok in rows)}/{len(rows)} "
                  f"certified, {costs[key]} interval ops, max endpoint gap {float(max(gaps)):.9g}")

    for tol in (0, 0.25, 32):
        keys = [(f"seed{i}", word(tol), 4) for i in range(8)]
        rows = [row for key in keys for row in expected[key]]
        print(f"{label} dense cap 4, tolerance {tol}: {sum(ok for _, ok in rows)}/{len(rows)} "
              f"certified, {sum(costs[k] for k in keys)} interval ops")
    return costs


if __name__ == "__main__":
    baseline = check(sys.argv[1], False)
    guided = check(sys.argv[1], True)
    assert guided["strip", word(0.25), 4] < baseline["strip", word(0.25), 4]
