"""Check absolute endpoint certificates with exact extrema and raw binary64 words."""
from fractions import Fraction as Q
import subprocess
import sys

from check_adaptive import decoded
from check_refinement import (
    Unknown, chord, decode, examples, factors, hull, inside, levels, midpoint, mul,
    oracle, references, select, word,
)


def coefficient(left, right, tol, cap):
    """Compute witness gaps as fractions. A positive gap rounds up to at most a
    finite binary64 tolerance exactly when the unrounded gap is at most that tolerance.
    This also handles differences that exceed the largest finite value.
    """
    initial = next(levels(left, right, 0))
    (a, c), (b, d) = left, right

    def update(w, x, y):
        try:
            lo, hi = decoded(mul(x, y))
        except Unknown:
            return w
        return min(w[0], hi), max(w[1], lo)

    def passes(box, w):
        lo, hi = decoded(box)
        return w[0]-lo <= tol and hi-w[1] <= tol

    w = decoded(initial)[::-1]
    if not passes(initial, w):
        w = update(update(w, a, c), b, d)
    if passes(initial, w):
        return initial, True

    pending = [(a, b, c, d, initial, w, cap)]
    result, certified = None, True
    pooled = w
    while pending:
        a, b, c, d, box, w, fuel = pending.pop()
        if fuel:
            try:
                lo, hi = chord(a, b, c, d)
                box = select(box[0], lo, False), select(box[1], hi, True)
            except Unknown:
                pass
            try:
                p, q = midpoint(a, b), midpoint(c, d)
            except Unknown:
                pass
            else:
                w = update(w, p, q)
                if fuel > 1 and not passes(box, w):
                    pending.append((p, b, q, d, box, w, fuel-1))
                    pending.append((a, p, c, q, box, w, fuel-1))
                    continue
        pooled = min(pooled[0], w[0]), max(pooled[1], w[1])
        result = box if result is None else hull(result, box)
        certified &= passes(box, w)
    return result, certified or passes(result, pooled)


def tolerances(name):
    yield word(0)
    yield word(2**-12)
    yield word(2**-8)
    if name == "off_center":
        yield word(1/8)
        yield word(1/8)-1
        yield word(1/16)
    if name == "floor":
        yield word(2**-59)
        yield word(2**-59)-1
    if name == "quadratic":
        for t in (-0.0, -1.0, float("nan"), float("inf"), 2**-1074):
            yield word(t)


def check(exe):
    depth = 6
    lines, requests, truth, expected = [], [], {}, {}
    for name, data in examples():
        x, w, b, u, d, v, c, t = data
        if oracle(data, 0) is not None:
            truth[name], _ = references(data, 0)
            ends = list(zip(factors(data, 0)[1], factors(data, 1)[1], strict=True))
        for raw in tolerances(name):
            tol = decode(raw)
            for cap in range(depth+1):
                key = name, raw, cap
                expected[key] = None
                if name in truth and tol is not None and tol >= 0:
                    expected[key] = [coefficient(l, r, tol, cap) for l, r in ends]
                for mode in range(4):
                    words = [mode, len(x), len(w), len(u), cap, raw, *(a for row in x+w for a in row),
                             *b, *(a for row in u for a in row), *d, *v, c, t]
                    lines.append(" ".join(map(str, words)))
                    requests.append((key, mode))
    result = subprocess.run([exe, "--certify"], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    seen, costs = {}, {}
    successes = complete = 0
    for (key, mode), line in zip(requests, result.stdout.splitlines(), strict=True):
        name, raw, cap = key
        tag, out, env, status, count, flags = line.split()
        assert (tag, env) == ("CERTIFY", "restored") and status in ("clean", "denormal")
        if out == "none":
            assert flags == "-" and expected[key] is None, (key, mode)
            continue
        successes += 1
        assert set(flags) <= {"0", "1"}
        pairs = [tuple(map(int, a.split(":"))) for a in out.split(",")]
        got = list(zip(pairs, (b == "1" for b in flags), strict=True))
        assert got == expected[key], (key, mode, got, expected[key])
        complete += "0" not in flags
        for i, ((box, ok), exact) in enumerate(zip(got, truth[name], strict=True)):
            lo, hi = decoded(box)
            assert inside(exact, (lo, hi)), (key, i, lo, hi, exact)
            if ok:
                assert max(exact[0]-lo, hi-exact[1]) <= decode(raw), (key, i, exact)
            if cap:
                prev, certified = seen[name, raw, cap-1][i]
                assert inside((lo, hi), decoded(prev))
                if certified:
                    assert ok
        if mode == 0:
            seen[key], costs[key] = got, int(count)
        assert costs[key] == int(count)

    def first(name, raw, cap):
        return seen[name, raw, cap][0][1]

    assert not first("quadratic", 0, 0) and first("quadratic", 0, 1)
    assert not first("off_center", 0, 2) and first("off_center", 0, 3)
    assert first("off_center", word(1/8), 1) and not first("off_center", word(1/8)-1, 1)
    assert not first("off_center", word(1/16), 1) and first("off_center", word(1/16), 2)
    assert first("floor", word(2**-59), 0) and not first("floor", word(2**-59)-1, depth)
    assert not first("floor", 0, depth)
    assert successes == (26*3+7)*(depth+1)*4
    print(f"PASS certified stopping: {len(lines)} requests across four modes, "
          f"{successes} enclosures, {complete} fully certified, {len(lines)-successes} unknowns")
    seeded = [n for n in truth if n.startswith("line")]
    for raw in (word(0), word(2**-12), word(2**-8)):
        rows = [(decoded(box), ok, t) for name in seeded
                for (box, ok), t in zip(seen[name, raw, depth], truth[name], strict=True)]
        ops = sum(costs[name, raw, depth] for name in seeded)
        certified = sum(ok for _, ok, _ in rows)
        worst = max((max(t[0]-b[0], b[1]-t[1]) for b, ok, t in rows if ok), default=Q(0))
        gap = f"{float(worst):.9g}" if certified else "n/a"
        print(f"Cap {depth}, tolerance {decode(raw)}: {certified}/{len(rows)} certified, "
              f"{ops} interval ops, max certified endpoint gap {gap}")
        if raw:
            assert certified == len(rows)


if __name__ == "__main__":
    check(sys.argv[1])
