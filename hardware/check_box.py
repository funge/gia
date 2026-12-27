"""Check the compiled box traversal against raw words and exact continuous extrema."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import random
import subprocess
import sys

import check_low_rank
import check_quadratic
import check_witness
from check_adaptive import decoded
from check_dot import add, rounded_pair
from check_refinement import Unknown, chord, decode, factors, hull, midpoint, mul, point, require, select, sub, word
from check_two_hidden import cases, exact, net, oracle
from gradient_width import extrema, inside, width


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
    slopes = list(map(sum, paths))
    return [int(v > 0) for v in slopes], [sum(map(abs, col)) for col in paths], slopes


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


def products_on_axis(n, h, k, axis):
    for j in range(h):
        yield j*(n+1)+axis
    for l in range(k):
        start = h*(n+1)+l*(h+2)
        yield from range(start, start+h)
        yield start+h+1


def interior_points(data, box, hint, parent, eps):
    """Recover each quadratic by interpolation at three exact rational points.
    The compiled selector instead propagates integer affine factors."""
    n, h, k = len(box), len(data[1]), len(data[3])
    widths = [decode(b)-decode(a) for a, b in box]
    scores = [w*abs(s) for w, s in zip(widths, hint[2], strict=True)]
    if not any(scores):
        return
    i = scores.index(max(scores))
    targets = []
    for q in products_on_axis(n, h, k, i):
        (a, b), upper, lower = parent[q]
        lo, hi = decode(a)+eps, decode(b)-eps
        if (upper > lo) != (lower < hi):
            targets.append((q, upper > lo, lo if upper > lo else hi))
    if not targets:
        return
    sides = [hint[0]]
    if any(w and j != i for j, w in enumerate(widths)):
        sides.append([1-j for j in hint[0]])
    a, b = decoded(box[i])
    for side in sides:
        anchor = [pair[j] for pair, j in zip(box, side, strict=True)]
        p = list(map(decode, anchor))
        samples = []
        for val in (a, (a+b)/2, b):
            p[i] = val
            samples.append(exact(data, p))
        for q, low, target in targets:
            left, mid, right = (Q(row[q]) for row in samples)
            A = 2*(left+right-2*mid)
            if not A or (A > 0) != low:
                continue
            B = right-left-A
            t = -B/(2*A)
            if not 0 < t < 1:
                continue
            value = left+t*(B+t*A)
            if (low and value > target) or (not low and value < target):
                continue
            x = a+(b-a)*t
            raw = min(rounded_pair(x), key=lambda w: (abs(decode(w)-x), w % 2))
            if a < decode(raw) < b:
                anchor[i] = raw
                yield tuple(map(point, anchor))
                break


def affine_bounds(data, hint, base):
    """Replay both interval faces, including signed zeros and local overflow."""
    x, w, _, u, *_ = data
    n, h, k = len(x), len(w), len(u)
    scores = [(decode(b)-decode(a))*abs(s) for (a, b), s in zip(x, hint[2], strict=True)]
    if not any(scores):
        return base
    axis = scores.index(max(scores))
    try:
        p, left = factors(data, 0, axis)
        q, right = factors(data, 1, axis)
    except Unknown:
        return base
    if p != q:
        return base
    out = list(base)
    for i in products_on_axis(n, h, k, axis):
        (a, c), (b, d) = left[i], right[i]
        if any(all(decode(v) == 0 for v in pair) for pair in (a+b, c+d)):
            continue
        try:
            lo, hi = chord(a, b, c, d)
        except Unknown:
            continue
        l, r = base[i]
        out[i] = select(l, lo, False), select(r, hi, True)
        assert inside(decoded(out[i]), decoded(base[i]))
    return out


def joint_bounds(data, base, quadratic=False, low_rank=False):
    """Replay coefficient arithmetic. The baseline has certified fixed masks,
    so recover them independently at the exact lower corner."""
    x, w, b, u, d, v, c, t = data
    if all(decode(a) == decode(b) for a, b in x):
        return base
    n = len(x)
    zero = [point(0)]*(n+1)

    def plus(a, b):
        return require(add(a, b))

    def dot(row, values):
        acc = point(0)
        for p, q in zip(row, values, strict=True):
            acc = plus(acc, mul(p, q))
        return acc

    def linear(row, offset, forms):
        out = [dot(map(point, row), (f[i] for f in forms)) for i in range(n+1)]
        out[-1] = plus(out[-1], point(offset))
        return out

    def at_corner(rows, biases, vals):
        return [decode(bias)+sum(decode(p)*q for p, q in zip(row, vals, strict=True))
                for row, bias in zip(rows, biases, strict=True)]

    def bound(f):
        return plus(dot(f[:-1], x), f[-1])

    def square(f):
        h = mul(point(word(0.5)), bound(f))
        lo, hi = mul(h, h)
        return select(0, lo, False), hi

    def meet(p, q):
        return select(p[0], q[0], False), select(p[1], q[1], True)

    def tighten(p, f, g):
        try:
            a = bound(f)
            if g is None:
                return meet(p, a)
            if decoded(a) == (0, 0):
                return meet(p, point(0))
            b = bound(g)
            if decoded(b) == (0, 0):
                return meet(p, point(0))
        except Unknown:
            return p
        try:
            p = meet(p, mul(a, b))
        except Unknown:
            pass
        try:
            pos, neg = (square([op(i, j) for i, j in zip(f, g, strict=True)])
                        for op in (plus, sub))
            return meet(p, sub(pos, neg))
        except Unknown:
            return p

    z = at_corner(w, b, [decode(a) for a, _ in x])
    r = at_corner(u, d, [max(0, val) for val in z])
    assert all(z) and all(r)
    first = [list(map(point, [*row, bias])) if val > 0 else zero
             for row, bias, val in zip(w, b, z, strict=True)]
    try:
        second = [linear(row, bias, first) if val > 0 else zero
                  for row, bias, val in zip(u, d, r, strict=True)]
        error = linear(v, c, second)
        error[-1] = sub(error[-1], point(t))
        delta = [[mul(point(p), q) for q in error] if val > 0 else zero
                 for p, val in zip(v, r, strict=True)]
        back = [linear([row[j] for row in u], 0, delta) if val > 0 else zero
                for j, val in enumerate(z)]
    except Unknown:
        return base
    inputs = [[point(word(int(i == j))) for j in range(n)]+[point(0)] for i in range(n)]
    entries = [(db, g) for db in back for g in inputs+[None]]
    for db, act in zip(delta, second, strict=True):
        entries.extend((db, g) for g in first+[None])
        entries.append((error, act))
    entries.append((error, None))
    result = [tighten(p, f, g) for p, (f, g) in zip(base, entries, strict=True)]
    assert all(inside(decoded(q), decoded(p)) for p, q in zip(base, result, strict=True))
    if quadratic:
        joint = result
        result = [check_quadratic.tighten(x, p, f, g)
                  for p, (f, g) in zip(joint, entries, strict=True)]
        assert all(inside(decoded(q), decoded(p)) for p, q in zip(joint, result, strict=True))
    if low_rank and sum(decode(a) < decode(b) for a, b in x) >= 2:
        previous = result
        result = [check_low_rank.tighten(x, p, f, g)
                  for p, (f, g) in zip(previous, entries, strict=True)]
        assert all(inside(decoded(q), decoded(p)) for p, q in zip(previous, result, strict=True))
    return result


def reference(data, guided, interior=False, affine=False, joint=False, quadratic=False, low_rank=False,
              witness=False, optimal=False, rational=False):
    hint = guidance(data) if guided else None
    x, *params = data

    @lru_cache(None)
    def run(box):
        node = (list(box), *params)
        base = oracle(node)
        if affine and base:
            base = affine_bounds(node, hint, base)
        if joint and base:
            base = joint_bounds(node, base, quadratic, low_rank)
        if rational and base:
            # Independently enumerate the edges and round only the extrema.
            # Keep the original words on a numerical singleton.
            return [(l, u) if decode(l) == decode(u) else
                    (select(l, rounded_pair(a)[0], False), select(u, rounded_pair(b)[1], True))
                    for (l, u), (a, b) in zip(base, continuous(node), strict=True)]
        return base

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
    def tightest(box):
        # Independent oracle for these small examples. Enumerate the exact
        # continuous extrema, then round outward just once.
        return [decoded((rounded_pair(l)[0], rounded_pair(u)[1]))
                for l, u in continuous((list(box), *params))]

    @lru_cache(None)
    def walk(box, cap, eps):
        parent = assess(box)
        if interior and parent:
            points = list(interior_points(data, box, hint, parent, eps))
            assert len(points) <= 2
            if witness:
                points.extend(check_witness.points(data, box, parent, eps))
            for p in points:
                sample = run(p)
                if sample is not None:
                    parent = [(pair, min(u, decode(b)), max(l, decode(a)))
                              for (pair, u, l), (a, b) in zip(parent, sample, strict=True)]
        if not cap or (parent and all(ok(cell, eps) or
                                     (optimal and decoded(cell[0]) == tightest(box)[i])
                                     for i, cell in enumerate(parent))):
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
        if optimal and table:
            return [(cell[0], ok(cell, eps), decoded(cell[0]) == best)
                    for cell, best in zip(table, tightest(tuple(x)), strict=True)]
        return table and [(cell[0], ok(cell, eps)) for cell in table]

    return expected


def fixtures():
    square = [(1, 2)]*2
    yield "tied", net([(1, 2)]*3, [(1, 1, 1)], [0], [(1,)], [0], [3], 0, 27)
    # Output weight 0 has gradient sum(x) * (w·x - t).
    for name, w, t in [("rank2", (3, 2), 17), ("parallel", (3, 3), 18),
                       ("rank3", (2, 3, 4), 27), ("reverse", (-3, -2), -17)]:
        n = len(w)
        bias = 1 - 2*sum(min(a, 0) for a in w)
        yield name, net([(1, 2)]*n, [(1,)*n, w], [0, bias],
                        [(1, 0), (0, 1)], [0, 0], [0, 1], 0, bias+t)
    yield 'pinned', net(square, [(3, -1)], [0], [(1,)], [0], [1], 0, 7)
    yield 'concave', net([(1, 2)], [(-3,)], [8], [(1,)], [0], [1], 0, 0)
    # The vertex bound divides by the least subnormal and overflows.
    yield 'vertex_overflow', net([(-1, 1)]*2, [(2**-1074, 1)], [3], [(1,)], [0], [1], 0, 3)
    yield 'joint_sum', net(square, [(1, 1)], [0], [(1,)], [0], [1], 0, 6)
    # A joint coefficient U*W overflows, even though U*(W*x) stays small.
    yield 'coeff_overflow', net([(2**-1023, 2**-1022)], [(2**1023,)], [0],
                                [(4,)], [0], [1], 0, 0)
    for name, bias, target in [('square', 2, 2), ('edge', 2, 2.5), ('kink', 0.5, 2)]:
        yield name, net(square, [(1, -1)], [bias], [(1,)], [0], [1], 0, target)
    yield 'maximum', net(square, [(-1, 1)], [3], [(1,)], [0], [1], 0, 2.5)
    yield 'third', net([(1, 2)], [(3,)], [0], [(1,)], [0], [1], 0, 8)
    yield 'veto', net([(1, 2)], [(3,)], [0], [(1,)], [0], [1], 0, 10)
    # dW has no stationary point inside the interval. The other blocks
    # must be able to propose their own interior sample.
    for bias in (1, 2):
        yield f'activation{bias}', net([(0, 1)], [(1,)], [bias], [(1,)], [1-bias], [1], 0, 3)
    yield 'negative', net([(-2, -1)], [(-1,)], [0], [(1,)], [0], [1], 0, 3)
    yield 'recover', net(square, [(1, 1)]*2, [0, 0], [(1, -1)], [1.5], [1], 0, 0)
    yield 'cube', net([(0.1, 0.4), (-1, 2), (-1, 0)], [(1, -1, 0.3), (0.1, 0, -2)],
                      [3, 1], [(1, -0.2), (-1, -1)], [1, -1], [0.3, -1], 1, 2)
    yield 'adjacent', net([(2**-1074, 2**-1073)], [(1,)], [0], [(1,)], [0], [1], 0, 0)
    big = float.fromhex("0x1.fffffffffffffp1023")
    # The first width overflows, although the gradient itself stays finite.
    yield 'width_overflow', net([(-big, big), (1, 2)], [(0, 1)], [0], [(1,)], [0], [1], 0, 1.5)
    # Subtracting the two x endpoints overflows in the dW chord. The
    # activation products in the same pass can still improve.
    yield 'curvature_overflow', net([(-2**1023, 2**1023)], [(2**-1024,)], [1],
                                    [(1,)], [0], [1], 0, 2)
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


def request_line(data, mode, cap, tol):
    x, w, b, u, d, v, c, t = data
    words = [mode, len(x), len(w), len(u), cap, tol,
             *(a for row in x+w for a in row), *b,
             *(a for row in u for a in row), *d, *v, c, t]
    return " ".join(map(str, words))


def check(exe, guided, interior=False, affine=False, joint=False, quadratic=False, low_rank=False,
          witness=False):
    lines, requests, expected, truth = [], [], {}, {}
    for name, data in fixtures():
        ref = reference(data, guided, interior, affine, joint, quadratic, low_rank, witness)
        x = data[0]
        tolerances = [0, 0.25, 32] if len(x) >= 2 else [0]
        if low_rank and (name.startswith("seed") or name in ("rank2", "rank3", "reverse")):
            tolerances.append(2**-12)
        if name == 'square':
            tolerances.extend([-1, float('nan'), float('inf')])
        if name in ("edge", "maximum"):
            tolerances.extend([23/16, 23/16-2**-52])
        if name in ("quadratic", "negative", "strip", "activation1", "activation2"):
            tolerances.extend([1.75, 1.75-2**-52])
        if name == "third":
            tolerances.extend([14/3, 14/3+2**-50])
        if name == "veto":
            tolerances.extend([17/3, 17/3+2**-50])
        for tol in map(word, tolerances):
            for cap in range(5):
                key = name, tol, cap
                expected[key] = ref(tol, cap)
                if expected[key] and name not in truth:
                    truth[name] = continuous(data)
                for mode in range(4):
                    lines.append(request_line(data, mode, cap, tol))
                    requests.append((key, mode))
    arg, label = ("--box-guided", "GUIDED_BOX") if guided else ("--box", "BOX")
    if interior:
        arg, label = "--box-interior", "INTERIOR_BOX"
    if affine:
        arg, label = "--box-affine", "AFFINE_BOX"
    if joint:
        arg, label = "--box-joint", "JOINT_BOX"
    if quadratic:
        arg, label = "--box-quadratic", "QUADRATIC_BOX"
    if low_rank:
        arg, label = "--box-low-rank", "LOW_RANK_BOX"
    if witness:
        arg, label = "--box-witness", "WITNESS_BOX"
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
    if low_rank:
        assert truth["tied"][-2] == (Q(-243, 4), -54)
        assert expected["tied", 0, 0][-2][1] == witness
        for name, (lo, hi) in {"rank2": (Q(-361, 12), -24), "parallel": (-27, -24),
                               "rank3": (Q(-196, 3), -54), "reverse": (24, Q(361, 12))}.items():
            assert truth[name][-5] == (lo, hi)
            assert expected[name, 0, 0][-5][0] == (rounded_pair(Q(lo))[0], rounded_pair(Q(hi))[1])
    if quadratic:
        for name in ("third", "veto", "concave", "pinned"):
            lo, hi = truth[name][0]
            assert expected[name, 0, 0][0][0] == (rounded_pair(lo)[0], rounded_pair(hi)[1])
        assert not expected["third", 0, 0][0][1]
        assert truth["pinned"][0] == (Q(-27, 4), -4)
        assert all(ok for _, ok in expected["pinned", 0, 0])
        assert all(ok for i in range(8)
                   for _, ok in expected[f"seed{i}", word(0.25), 0])
        assert truth["concave"][0] == (4, Q(16, 3))
        assert expected["vertex_overflow", 0, 0][0] == reference(
            dict(fixtures())["vertex_overflow"], True, True, True, True)(0, 0)[0]
    if affine:
        if joint:
            assert all(ok for _, ok in expected["square", 0, 0])
            assert all(ok for _, ok in expected["edge", 0, 0])
            assert decoded(expected["joint_sum", 0, 0][-2][0]) == (-9, -8)
            assert decoded(expected["joint_sum", 0, 0][3][0]) == (-9, -8)
            assert expected["coeff_overflow", 0, 0] == reference(
                dict(fixtures())["coeff_overflow"], True, True, True)(0, 0)
        else:
            assert decoded(expected["square", 0, 0][0][0]) == (Q(-3, 2), 2)
            assert decoded(expected["edge", 0, 0][0][0]) == (-2, 1)
        assert all(ok for _, ok in expected["quadratic", 0, 0])
        assert decoded(expected["quadratic", 0, 0][0][0]) == (Q(-9, 4), -2)
        overflow = expected["curvature_overflow", 0, 0]
        assert decoded(overflow[0][0]) == (-(1 if quadratic else 3)*2**1022, 3*2**1022)
        assert decoded(overflow[2][0]) == (-1, Q(-3, 4))
    else:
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
    if not affine:
        for name, tol in [("quadratic", 1.75), ("negative", 1.75),
                          ("edge", 23/16), ("maximum", 23/16)]:
            assert expected[name, word(tol), 0][0][1] == interior, name
            assert not expected[name, word(tol)-1, 0][0][1], name
        assert expected["activation1", word(1.75), 0][2][1] == interior
        assert expected["activation2", word(1.75), 0][4][1] == interior
        assert not expected["activation2", word(1.75), 0][2][1]
        assert truth["third"][0][0] == Q(-16, 3)
        assert expected["third", word(14/3), 0][0][1] == interior
        # The exact vertex at 5/3 would meet the gap threshold. Its nearest
        # word, evaluated with directed operations, needs one more tolerance ulp.
        assert truth["veto"][0][0] == Q(-25, 3)
        assert not expected["veto", word(17/3), 0][0][1]
        assert expected["veto", word(17/3)+1, 0][0][1] == interior
    if not joint:
        assert costs["square", word(32), 4] < costs["square", 0, 4]
    assert costs["seed0", word(32), 4] < costs["seed0", 0, 4]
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

    if low_rank:
        for cap in (0, 4):
            keys = [(f"seed{i}", word(2**-12), cap) for i in range(8)]
            count = sum(ok for key in keys for _, ok in expected[key])
            assert count == (184 if witness else (130 if not cap else 138))
            print(f"{label} dense cap {cap}, tolerance 1/4096: {count}/184 certified, "
                  f"{sum(costs[k] for k in keys)} interval ops")
    for tol in (0, 0.25, 32):
        keys = [(f"seed{i}", word(tol), 4) for i in range(8)]
        rows = [row for key in keys for row in expected[key]]
        print(f"{label} dense cap 4, tolerance {tol}: {sum(ok for _, ok in rows)}/{len(rows)} "
              f"certified, {sum(costs[k] for k in keys)} interval ops")
    for name, tol in [("edge", 23/16), ("quadratic", 1.75), ("strip", 1.75),
                      ("third", 14/3), ("veto", 17/3), ("veto", 17/3+2**-50)]:
        rows = expected[name, word(tol), 0]
        print(f"{label} {name}, tolerance {tol}: {sum(ok for _, ok in rows)}/{len(rows)} "
              f"certified at root, {costs[name, word(tol), 4]} interval ops at cap 4")
    # Compare with the exact continuous range. Every raw endpoint above
    # has already been matched to the compiled output in every mode.
    excess = {}
    for cap, tol in ((0, 0.25), (4, 0.25), (4, 0)):
        excess[cap, tol] = [
            width(decoded(pair))-width(true)
            for name in (f"seed{i}" for i in range(8))
            for (pair, _), true in zip(expected[name, word(tol), cap], truth[name], strict=True)
        ]
    return costs, excess


def root_cases():
    rng = random.Random(20261226)
    data = []
    for i in range(96):
        n = 2+i%4
        x = [(-1, 1)]*n
        if n > 2 and i%3 == 0:
            x[-1] = (0, 0)
        w = [tuple(rng.randint(-4, 4) for _ in x) for _ in range(2)]
        if i%6 == 0:
            w[1] = tuple(2*a for a in w[0])
        if i%7 == 0:
            w[0] = tuple(a*0.1 for a in w[0])
        if i%8 == 0:
            w[1] = tuple(-a for a in w[0])
        b = [sum(map(abs, row))+1 for row in w]
        if i%5 == 0:
            b[1] *= -1
        v = [rng.choice([-1, 1]), rng.choice([-2, 0, 2])]
        target = sum((max(0, a)+1)*j for a, j in zip(b, v, strict=True))+rng.randint(-3, 3)
        data.append(net(x, w, b, [(1, 0), (0, 1)], [1, 1], v, 0, target))
    # The last ratio 1 / 2^-1074 overflows after two successful pivots.
    data.append(net([(1, 2)]*3, [(1, 1, 2**-1074), (3, 2, 1)], [0, 0],
                    [(1, 0), (0, 1)], [0, 0], [0, 1], 0, 17))
    return data


def check_roots(exe):
    """Compare native clients with continuous extrema at depth zero."""
    data = root_cases()

    def run(mode, tol=0):
        lines = [request_line(d, i%4, 0, word(tol)) for i, d in enumerate(data)]
        res = subprocess.run([exe, "--box-"+mode], input="\n".join(lines)+"\n",
                             text=True, capture_output=True, check=True, timeout=120)
        for line in res.stdout.splitlines():
            tag, pairs, env, status, _, flags, *optimal = line.split()
            assert len(optimal) == int(mode in ("optimal", "rational"))
            assert tag == mode.upper().replace("-", "_")+"_BOX" and env == "restored"
            assert status in ("clean", "denormal") and pairs != "none"
            yield [tuple(map(int, p.split(":"))) for p in pairs.split(",")], flags, *optimal

    total = narrower = old = new = verified = 0
    counts = {0: [0, 0], 2**-12: [0, 0]}
    runs = [run("quadratic"), run("low-rank"), run("witness"),
            run("low-rank", 2**-12), run("witness", 2**-12), run("optimal"), run("rational")]
    for d, (before, _), base, samples, relaxed, extra, result, exact_box in zip(data, *runs, strict=True):
        assert result[:2] == samples
        after, _ = base
        truth = continuous(d)
        for eps, previous, proposed in [(0, base, samples), (2**-12, relaxed, extra)]:
            assert previous[0] == proposed[0] == after
            for f, g, t, pair in zip(previous[1], proposed[1], truth, after, strict=True):
                assert f <= g and g in "01"
                if g == "1":
                    l, r = decoded(pair)
                    assert max(t[0]-l, r-t[1]) <= eps
                if d is not data[-1]:
                    counts[eps][0] += f == "1"
                    counts[eps][1] += g == "1"
        if d is data[-1]:
            assert before[-5] == after[-5]
        ref = reference(d, True, True, True, True, True, True)(0, 0)
        for t, a, b, (pair, _), bit, out, flag in zip(
                truth, before, after, ref, result[2], exact_box[0], exact_box[2], strict=True):
            assert b == pair and inside(t, decoded(b)) and inside(decoded(b), decoded(a))
            best = decoded((rounded_pair(t[0])[0], rounded_pair(t[1])[1]))
            assert decoded(out) == best and flag == "1", (t, decoded(out), best, flag)
            assert bit in "01" and (bit == "0" or decoded(b) == best)
            if d is data[-1]:
                continue
            verified += bit == "1"
            total += 1
            narrower += decoded(b) != decoded(a)
            old += decoded(a) == best
            new += decoded(b) == best
    assert counts[0][0] < counts[0][1] < total
    assert counts[2**-12][0] < counts[2**-12][1] == total
    for eps, (a, b) in counts.items():
        print(f"PASS witness roots: tolerance {eps}, {a} -> {b} of {total} certified")
    assert new > old
    # Coverage regression for this fixed seed. The search is only proved sound.
    assert verified == new
    print(f"PASS rational roots: {total-new} contractions, {total}/{total} optimal")
    print(f"PASS optimal roots: {verified}/{new} tightest pairs certified out of {total}")
    print(f"PASS support sweep: {narrower}/{total} narrower, tightest binary64 pairs "
          f"{old} -> {new}, overflow fallback preserved")


def compare(label, old, new):
    for key, before in old.items():
        cap, tol = key
        pairs = list(zip(before, new[key], strict=True))
        narrower = sum(a > b for a, b in pairs)
        wider = sum(a < b for a, b in pairs)
        assert narrower > 0 and (cap != 0 or wider == 0)
        print(f"Dense {label}, cap {cap}, tolerance {tol}: {narrower}/{len(pairs)} "
              f"narrower, {wider} wider, summed excess width "
              f"{float(sum(before)):.6g} -> {float(sum(new[key])):.6g}")


if __name__ == "__main__":
    baseline, _ = check(sys.argv[1], False)
    guided, _ = check(sys.argv[1], True)
    interior, old = check(sys.argv[1], True, True)
    affine, new = check(sys.argv[1], True, True, True)
    assert affine["quadratic", 0, 4] < interior["quadratic", 0, 4]
    assert interior["quadratic", word(1.75), 4] < guided["quadratic", word(1.75), 4]
    assert guided["strip", word(0.25), 4] < baseline["strip", word(0.25), 4]
    joint, joint_excess = check(sys.argv[1], True, True, True, True)
    assert joint["edge", 0, 4] < affine["edge", 0, 4]
    quadratic, quad_excess = check(sys.argv[1], True, True, True, True, True)
    assert quadratic["third", 0, 4] < joint["third", 0, 4]
    assert quadratic["pinned", 0, 4] < joint["pinned", 0, 4]
    rank, rank_excess = check(sys.argv[1], True, True, True, True, True, True)
    witness, same = check(sys.argv[1], True, True, True, True, True, True, True)
    assert same[0, 0.25] == rank_excess[0, 0.25]
    keys = [(f"seed{i}", word(2**-12), 4) for i in range(8)]
    assert sum(witness[k] for k in keys) < sum(rank[k] for k in keys)
    compare("affine vs interior", old, new)
    compare("joint vs affine", new, joint_excess)
    compare("quadratic vs joint", joint_excess, quad_excess)
    compare("low rank vs quadratic", quad_excess, rank_excess)
    check_roots(sys.argv[1])
