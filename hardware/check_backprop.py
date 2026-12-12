"""Check compiled binary64 gradient words and exact rational containment."""
import subprocess
import sys

from check_dot import INF, MAX, SIGN, add, decode, multiply
from check_relu import affine, cases as forward_cases, exact_affine, model, oracle, point, word


def product(a, b):
    corners = [x*y for x in a for y in b]
    return min(corners), max(corners)


def reference(net, target):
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
        if decode(z[1]) < 0:
            rounded.extend([point(0)] * (len(inputs)+2))
            real.extend([point(0)] * (len(inputs)+2))
        elif decode(z[0]) > 0:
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
    yield "tiny_active", model([(1, 1)], [(0,)], [float.fromhex("0x1p-1074")], [2], 0), word(1)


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
    successes = denormals = 0
    seen = {}
    for (mode, name, net, t), line in zip(requests, output):
        tag, out, env, status = line.split()
        assert (tag, env) == ("BACKPROP", "restored") and status in ("clean", "denormal"), line
        denormals += status == "denormal"
        got = None if out == "none" else [tuple(map(int, a.split(":"))) for a in out.split(",")]
        expected, exact = reference(net, t)
        assert got == expected, (mode, name, got, expected)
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
    for case in ("subnormal", "negative_subnormal", "signed_zero", "crossing",
                 "db_overflow", "dw_overflow", "dv_overflow", "dc_overflow"):
        assert seen[0, case] is None, case
    print(f"PASS ReLU backprop: {len(requests)} calls, {successes} enclosures, "
          f"{len(requests)-successes} unknowns, {denormals} extra denormal flags")


if __name__ == "__main__":
    check(sys.argv[1])
