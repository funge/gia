"""Check compiled binary64 gradient words and exact rational containment."""
import subprocess
import sys

from check_dot import INF, MAX, SIGN, add, decode, multiply, rounded_pair
from check_relu import affine, cases as forward_cases, exact_affine, model, oracle, point, word


class PointWidths:
    """Compare point gradients with rounding the exact result just once."""
    def __init__(self):
        self.runs = self.unknown = self.total = self.best = self.single = 0
        self.nonzero = self.best_nonzero = 0

    def record(self, got, real):
        if got is None:
            self.unknown += 1
            return
        self.runs += 1
        for (l, u), (a, b) in zip(got, real, strict=True):
            assert a == b
            pair = decode(l), decode(u)
            self.total += 1
            tight = pair == tuple(map(decode, rounded_pair(a)))
            self.best += tight
            if a:
                self.nonzero += 1
                self.best_nonzero += tight
            self.single += pair[0] == pair[1]

    def report(self, label):
        print(f"{label} point cases: {self.runs} successful, {self.unknown} unknown; "
              f"{self.best}/{self.total} tightest binary64 pairs, {self.single} singletons, "
              f"{self.best_nonzero}/{self.nonzero} tightest among nonzero coefficients")


def is_point(box):
    return all(decode(a) == decode(b) for a, b in box)


def product(a, b):
    corners = [x*y for x in a for y in b]
    return min(corners), max(corners)


def reference(net, target, *, recover=True):
    out, exact = oracle(net)
    if out is None or decode(target) is None:
        return None, None
    error = add(out, point(target ^ SIGN))
    if error is None:
        return None, None
    e = tuple(q - decode(target) for q in exact)
    inputs, rows, biases, weights, _ = net
    box = [tuple(map(decode, a)) for a in inputs]
    rounded, real = [], []
    for row, b, v in zip(rows, biases, weights):
        z = affine(inputs, row, b)
        exact_z = exact_affine(box, row, b)
        assert decode(z[0]) <= exact_z[0] <= exact_z[1] <= decode(z[1])
        # Use the rational extrema for the mask, never for the rounded products.
        lo, hi = exact_z if recover else tuple(map(decode, z))
        if hi < 0:
            rounded.extend([point(0)] * (len(inputs)+2))
            real.extend([point(0)] * (len(inputs)+2))
        elif lo > 0:
            db = multiply(error, point(v))
            if db is None:
                return None, None
            rounded.extend(multiply(db, a) for a in inputs)
            rounded.extend([db, multiply(error, z)])
            exact_db = product(e, point(decode(v)))
            real.extend(product(exact_db, a) for a in box)
            real.extend([exact_db, product(e, exact_z)])
        else:
            return None, None
    if None in rounded:
        return None, None
    return rounded + [error], real + [e]


def cases():
    for name, net in forward_cases():
        yield name, net, word(2)
    fixture = model([(2, 2), (-3, -3)], [(1, 1), (0, 1)], [3, 1], [-2, 5], 1)
    yield "fixture", fixture, word(2)
    yield "bad_target", fixture, INF
    yield "nan_target", fixture, INF | 1
    yield "box", model([(1, 2), (-3, -2)], [(2, -1), (-1, 1)], [1, 0], [3, 4], 1), word(2)
    yield "inexact", model([(0.1, 0.2)], [(0.3,)], [0.1], [-0.2], 1), word(0.4)
    big = float.fromhex("0x1.fffffffffffffp1023")
    # Large v would overflow e*v. The inactive branch must skip it.
    yield "inactive", model([(1, 1)], [(0,)], [-1], [big], 2), word(0)
    yield "db_overflow", model([], [()], [0.5], [big], 0), word(0)
    yield "dw_overflow", model([(big, big)], [(0,)], [1], [2], 0), word(0)
    yield "dv_overflow", model([], [()], [big], [0], 2), word(0)
    yield "dc_overflow", model([], [], [], [], big), word(-big)
    tiny = float.fromhex("0x1p-1074")
    yield "tiny_active", model([(1, 1)], [(0,)], [tiny], [2], 0), word(1)
    yield "tiny_box", model([(tiny, 2*tiny)], [(0.5,)], [0], [3], 0), word(1)
    yield "negative_weight", model([(-2*tiny, -tiny)], [(-0.5,)], [0], [3], 0), word(1)
    yield "recovered_inactive", model([(tiny, tiny)], [(-0.5,)], [0], [big], 2), word(0)
    yield "touch_lower", model([(0, tiny)], [(0.5,)], [0], [2], 0), word(1)
    yield "touch_upper", model([(-tiny, 0)], [(0.5,)], [0], [2], 0), word(1)
    yield "tiny_crossing", model([(-tiny, tiny)], [(0.5,)], [0], [2], 0), word(1)
    yield "two_masks", model([(tiny, tiny)], [(0.5,), (-0.5,)], [0, 0], [1, big], 2), word(0)
    # Rounding in a large cancellation spans both signs even for a point input.
    for name, bias in (("positive", -0.5), ("zero", -1), ("negative", -2)):
        yield "cancel_"+name, model([(1, 1)]*3, [(2**54, 1, -2**54)], [bias], [2], 0), word(3)


def check(exe):
    requests = [(mode, *case) for mode in range(4) for case in cases()]
    lines = []
    for mode, _, (x, w, b, v, c), t in requests:
        lines.append(" ".join(map(str, [mode, len(x), len(w),
            *(u for a in x for u in a), *(u for r in w for u in r), *b, *v, c, t])))
    result = subprocess.run([exe, "--backprop"], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    output = result.stdout.splitlines()
    assert len(output) == len(requests), result.stderr
    widths = PointWidths()
    successes = denormals = recovered = 0
    seen = {}
    for (mode, name, net, t), line in zip(requests, output):
        tag, out, env, status = line.split()
        assert (tag, env) == ("BACKPROP", "restored") and status in ("clean", "denormal"), line
        denormals += status == "denormal"
        got = None if out == "none" else [tuple(map(int, a.split(":"))) for a in out.split(",")]
        expected, exact = reference(net, t)
        assert got == expected, (mode, name, got, expected)
        if mode == 0 and is_point(net[0]):
            widths.record(got, exact)
        strict, _ = reference(net, t, recover=False)
        if strict is not None:
            assert got == strict, (mode, name, "changed a strict result")
        elif got is not None:
            recovered += 1
        if got is not None:
            successes += 1
            for (l, u), (a, b) in zip(got, exact, strict=True):
                assert decode(l) <= a <= b <= decode(u), (mode, name, l, u, a, b)
        seen[mode, name] = None if got is None else [tuple(map(decode, a)) for a in got]
    assert seen[0, "fixture"] == list(map(point, [20, -30, 10, -10, 0, 0, 0, 0, -5]))
    assert seen[0, "inactive"] == list(map(point, [0, 0, 0, 2]))
    assert multiply(point(word(2)), point(MAX)) is None
    assert seen[0, "tiny_active"] is not None and seen[0, "inexact"] is not None
    # Exactly halfway. Nearest-even picks zero, while directed endpoints disagree.
    assert decode(1) / 2 > 0 and word(float(decode(1) / 2)) == 0
    assert multiply(point(1), point(word(0.5))) == (0, 1)
    assert seen[0, "subnormal"][1][1] < 0  # e*v is nonzero, even though nearest z is zero
    assert seen[0, "negative_subnormal"] == list(map(point, [0, 0, 0, -2]))
    assert seen[0, "recovered_inactive"] == seen[0, "inactive"]
    for case in ("tiny_box", "negative_weight", "two_masks", "bias_after_dot",
                 "cancel_positive", "cancel_negative"):
        assert seen[0, case] is not None, case
    for case in ("signed_zero", "crossing", "touch_lower", "touch_upper", "tiny_crossing",
                 "cancel_zero", "db_overflow", "dw_overflow", "dv_overflow", "dc_overflow"):
        assert seen[0, case] is None, case
    widths.report("One hidden layer")
    print(f"PASS ReLU backprop: {len(requests)} calls, {successes} enclosures, "
          f"{recovered} recovered, {len(requests)-successes} unknowns, {denormals} extra denormal flags")


if __name__ == "__main__":
    check(sys.argv[1])
