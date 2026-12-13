"""Compare compiled batch gradients with directed words and exact rational bounds."""
from fractions import Fraction
import subprocess
import sys

from check_backprop import PointWidths, cases as single_cases, is_point, reference
from check_dot import INF, SIGN, add, decode, rounded_pair
from check_relu import model, point, word


def cases():
    for name, net, target in single_cases():
        yield "single_" + name, net, [(net[0], target)]
    fixture = model([(2, 2), (-3, -3)], [(1, 1), (0, 1)], [3, 1], [-2, 5], 1)
    first = fixture[0], word(2)
    second = (point(word(-6)), point(word(1))), word(8)
    yield "opposite", fixture, [first, second]
    yield "duplicate", fixture, [first, first, second]
    yield "empty", fixture, []
    yield "invalid_empty", (*fixture[:-1], INF), []
    yield "bad_target", fixture, [first, (second[0], INF)]
    yield "boxes", fixture, [
        (((word(2), word(3)), (word(-3), word(-2))), word(2)),
        (((word(-8), word(-7)), (word(1), word(2))), word(8))]
    tiny = model([(0, 0)], [(0.5,)], [0], [1], 0)
    active = (point(1),), word(1)
    inactive = (point(SIGN | 1),), word(2)
    yield "recovery", tiny, [active, inactive]
    yield "kink", tiny, [active, ((point(0),), word(2)), inactive]
    yield "cross", tiny, [active, (((SIGN | 1, 1),), word(0))]
    yield "reversed", tiny, [inactive, (((2, 1),), word(1))]
    bias = model([], [], [], [], 0)
    big = float.fromhex("0x1.fffffffffffffp1023")
    for name, errors in [
        ("third", [1, 0, 0]), ("tiny", [2**-1074, 0]), ("negative", [-2**-1074, 0]),
        ("overflow", [big, big]), ("intermediate", [big, big, -big]),
        ("cancel_first", [big, -big, big]), ("wide", [2**54, 1, -2**54]),
        ("narrow", [2**54, -2**54, 1]), ("many", [1, -2]*128),
    ]:
        yield name, bias, [((), word(-e)) for e in errors]


def divide(a, k):
    # k is positive and exactly representable for every protocol size.
    def endpoint(w, index):
        return rounded_pair(decode(w)/k, bool(w & SIGN), bool(w & SIGN))[index]
    return endpoint(a[0], 0), endpoint(a[1], 1)


def oracle(net, samples, average):
    x, w, b, v, c = net
    if average and not samples:
        return None, None
    if any(decode(a) is None for a in [*b, *v, c, *(a for r in w for a in r)]):
        return None, None
    rounded = [point(0)] * (len(w)*(len(x)+2)+1)
    exact = [point(Fraction(0))] * len(rounded)
    for box, target in samples:
        g, e = reference((box, w, b, v, c), target)
        if g is None:
            return None, None
        rounded = [add(a, b) for a, b in zip(rounded, g, strict=True)]
        if None in rounded:
            return None, None
        exact = [(l+a, u+b) for (l, u), (a, b) in zip(exact, e, strict=True)]
    if average:
        k = len(samples)
        rounded = [divide(a, k) for a in rounded]
        exact = [(a/k, b/k) for a, b in exact]
    return rounded, exact


def check(exe, average):
    kind = "mean" if average else "sum"
    requests = [(mode, *case) for mode in range(4) for case in cases()]
    lines = []
    for mode, _, (x, w, b, v, c), samples in requests:
        lines.append(" ".join(map(str, [mode, len(x), len(w), len(samples),
            *(a for box, _ in samples for pair in box for a in pair),
            *(a for r in w for a in r), *b, *v, c, *(t for _, t in samples)])))
    result = subprocess.run([exe, "--batch-"+kind], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    widths = PointWidths()
    seen = {}
    successes = denormals = 0
    for (mode, name, net, samples), line in zip(requests, result.stdout.splitlines(), strict=True):
        tag, out, env, status = line.split()
        assert (tag, env) == ("BATCH_"+kind.upper(), "restored") and status in ("clean", "denormal")
        denormals += status == "denormal"
        got = None if out == "none" else [tuple(map(int, a.split(":"))) for a in out.split(",")]
        expected, exact = oracle(net, samples, average)
        assert got == expected, (kind, mode, name, got, expected)
        if mode == 0 and len(samples) > 1 and all(is_point(box) for box, _ in samples):
            widths.record(got, exact)
        if got is not None:
            successes += 1
            for (l, u), (a, b) in zip(got, exact, strict=True):
                assert decode(l) <= a <= b <= decode(u), (mode, name, l, u, a, b)
        seen[mode, name] = None if got is None else [tuple(map(decode, a)) for a in got]
    scale = 2 if average else 1
    assert seen[0, "opposite"] == [point(Fraction(a, scale))
                                    for a in [20, -30, 10, -10, -90, 15, 15, 6, -2]]
    assert seen[0, "empty"] == (None if average else [point(0)]*9)
    for name in ("bad_target", "kink", "cross", "reversed", "overflow", "intermediate", "invalid_empty"):
        assert seen[0, name] is None, name
    for name in ("boxes", "recovery", "cancel_first", "many", "duplicate"):
        assert seen[0, name] is not None, name
    if average:
        assert seen[0, "tiny"] == [(0, decode(1))]
        assert seen[0, "third"][0][0] < Fraction(1, 3) < seen[0, "third"][0][1]
    else:
        assert seen[0, "wide"] == [(0, 4)] and seen[0, "narrow"] == [point(1)]
    widths.report("Multi-example batch "+kind)
    print(f"PASS batch {kind}: {len(requests)} calls, {successes} enclosures, "
          f"{len(requests)-successes} unknowns, {denormals} extra denormal flags")


if __name__ == "__main__":
    for average in (False, True):
        check(sys.argv[1], average)
