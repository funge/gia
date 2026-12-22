"""Check adaptive pruning against directed words and exact quadratic ranges."""
from fractions import Fraction as Q
import subprocess
import sys

from check_refinement import (
    Unknown, chord, decode, examples, factors, hull, inside, levels, midpoint, mul,
    oracle, references, select, width,
)


def decoded(pair):
    return tuple(map(decode, pair))


def adaptive(left, right, depth):
    """Replay the tree with independently rounded operations and a work list."""
    initial = next(levels(left, right, 0))
    if not depth or width(decoded(initial)) == 0:
        return initial
    (a, c), (b, d) = left, right
    try:
        samples = hull(mul(a, c), mul(b, d))
    except Unknown:
        samples = None

    pending = [(a, b, c, d, initial, samples, depth)]
    result = None
    while pending:
        a, b, c, d, bound, samples, fuel = pending.pop()
        try:
            lo, hi = chord(a, b, c, d)
            bound = select(bound[0], lo, False), select(bound[1], hi, True)
        except Unknown:
            pass

        def settled():
            return samples is not None and inside(decoded(bound), decoded(samples))

        if fuel > 1 and not settled():
            try:
                p, q = midpoint(a, b), midpoint(c, d)
            except Unknown:
                pass
            else:
                try:
                    if samples is not None:
                        samples = hull(samples, mul(p, q))
                except Unknown:
                    pass
                if not settled():
                    pending.append((p, b, q, d, bound, samples, fuel-1))
                    pending.append((a, p, c, q, bound, samples, fuel-1))
                    continue
        # Every terminal cell contributes its complete certified interval.
        result = bound if result is None else hull(result, bound)
    return result


def run(exe, flag, lines):
    result = subprocess.run([exe, flag], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True, timeout=120)
    for line in result.stdout.splitlines():
        tag, out, env, status, count = line.split()
        assert tag == ("ADAPTIVE" if flag == "--adaptive" else "REFINE")
        assert env == "restored" and status in ("clean", "denormal")
        pairs = None if out == "none" else tuple(tuple(map(int, a.split(":"))) for a in out.split(","))
        yield pairs, int(count)


def check(exe):
    depth = 6
    lines, requests, truth, uniform, expected = [], [], {}, {}, {}
    for name, data in examples():
        x, w, b, u, d, v, c, t = data
        uniform[name] = oracle(data, depth)
        if uniform[name] is not None:
            truth[name], _ = references(data, depth)
            ends = list(zip(factors(data, 0)[1], factors(data, 1)[1], strict=True))
        for cap in range(depth+1):
            expected[name, cap] = None if name not in truth else tuple(
                adaptive(l, r, cap) for l, r in ends)
            for mode in range(4):
                words = [mode, len(x), len(w), len(u), cap, *(a for row in x+w for a in row),
                         *b, *(a for row in u for a in row), *d, *v, c, t]
                lines.append(" ".join(map(str, words)))
                requests.append((name, cap, mode))

    seen, costs = {}, {}
    successes = 0
    for key, (actual, ac), (baseline, uc) in zip(
            requests, run(exe, "--adaptive", lines), run(exe, "--refine-count", lines), strict=True):
        name, cap, mode = key
        assert actual == expected[name, cap], (key, actual, expected[name, cap])
        assert baseline == (None if name not in truth else uniform[name][cap]), key
        if actual is None:
            continue
        successes += 1
        pairs = list(map(decoded, actual))
        if cap <= 1:
            assert pairs == list(map(decoded, baseline)), key
        for j, (interval, exact) in enumerate(zip(pairs, truth[name], strict=True)):
            assert inside(exact, interval), (key, j, exact, interval)
            if cap:
                assert inside(interval, seen[name, cap-1][j]), (key, j)
        if mode == 0:
            seen[name, cap] = pairs
            costs[name, cap] = ac, uc
        assert costs[name, cap] == (ac, uc)
    assert seen["quadratic", depth][0] == (Q(-9, 4), -2)
    assert seen["off_center", 3][0] == (Q(-169, 64), Q(-9, 4))
    assert seen["retry", 2][0] == (-2**1020, 2**1022)
    assert seen["stall", depth][0] == seen["stall", 1][0]
    assert costs["quadratic", 2][0] == costs["quadratic", depth][0]
    assert successes == 26*(depth+1)*4
    print(f"PASS adaptive refinement under four modes: {len(lines)} calls, "
          f"{successes} enclosures, {len(lines)-successes} unknowns")
    seeded = [n for n in truth if n.startswith("line")]
    for cap in (1, 2, 4, depth):
        ac, uc = (sum(costs[n, cap][i] for n in seeded) for i in (0, 1))
        rows = [(a, decoded(u), t) for n in seeded
                for a, u, t in zip(seen[n, cap], uniform[n][cap], truth[n], strict=True)]
        ae = sum(width(a)-width(t) for a, _, t in rows)
        ue = sum(width(u)-width(t) for _, u, t in rows)
        print(f"Cap {cap}, adaptive vs uniform: {ac} vs {uc} interval ops, "
              f"excess {float(ae):.8g} vs {float(ue):.8g}, "
              f"{sum(a == u for a, u, _ in rows)}/{len(rows)} equal bounds")
        if cap == depth:
            assert ac < uc and ae <= ue


if __name__ == "__main__":
    check(sys.argv[1])
