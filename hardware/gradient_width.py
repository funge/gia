"""Exact rational width accounting for successful two-layer point and line tests."""
from fractions import Fraction as Q

from check_backprop import product
from check_dot import decode, rounded_pair
from check_relu import exact_affine, point


def rational_pass(data):
    """Replay the independent interval graph without any intermediate rounding."""
    x, w, b, u, d, v, c, t = data
    box = [tuple(map(decode, pair)) for pair in x]
    # The box can be interpreted as a single shared line only in these cases.
    assert sum(l != r for l, r in box) <= 1

    def layer(inputs, rows, biases):
        out = []
        for row, bias in zip(rows, biases, strict=True):
            lo, hi = exact_affine(inputs, row, bias)
            assert hi < 0 or 0 < lo
            out.append((lo, hi) if lo > 0 else point(Q(0)))
        return out

    a = layer(box, w, b)
    z = layer(a, u, d)
    error = tuple(r - decode(t) for r in exact_affine(z, v, c))
    delta = [product(error, point(decode(weight))) if lo > 0 else point(Q(0))
             for weight, (lo, _) in zip(v, z, strict=True)]
    g = []
    for j, (lo, _) in enumerate(a):
        db = exact_affine(delta, [row[j] for row in u], 0) if lo > 0 else point(Q(0))
        g.extend(product(db, pair) for pair in box)
        g.append(db)
    for db, act in zip(delta, z, strict=True):
        g.extend(product(db, pair) for pair in a)
        g.extend([db, product(error, act)])
    return g + [error]


def extrema(left, middle, right):
    """Strict masks make the coefficient quadratic. Recover the vertex exactly."""
    a = 2*(left + right - 2*middle)
    b = right - left - a
    values = [left, right]
    if a:
        vertex = -b / (2*a)
        if 0 < vertex < 1:
            values.append(left + vertex*(b + a*vertex))
    return min(values), max(values)


def outward(pair):
    l, u = pair
    return decode(rounded_pair(l)[0]), decode(rounded_pair(u)[1])


def width(pair):
    return pair[1] - pair[0]


def inside(i, j):
    return j[0] <= i[0] <= i[1] <= j[1]


def account(data, directed, exact):
    # Strict interval signs here independently justify quadratic interpolation.
    ordinary = rational_pass(data)
    box = [tuple(map(decode, pair)) for pair in data[0]]
    samples = [exact(data, [l + (r-l)*s for l, r in box]) for s in (0, Q(1, 2), 1)]
    records = []
    for triple, c, d in zip(zip(*samples, strict=True), ordinary, directed, strict=True):
        a = extrema(*map(Q, triple))
        b = outward(a)
        e = outward(c)
        assert inside(a, c) and inside(c, d), (a, c, d)
        assert inside(a, b) and inside(b, e) and inside(e, d), (a, b, e, d)
        wa, wb, wc, we, wd = map(width, (a, b, c, e, d))
        # C and B need not be nested. Never charge both C-A and B-A as
        # independent components of the same decomposition.
        parts = (wa, wb-wa, we-wb, wd-we)
        assert min(parts) >= 0 and sum(parts) == wd
        records.append((parts, wc-wa))
    return records


def report(records):
    # Indices follow the compiled row protocol, including the bias after dW.
    assert records["quadratic"][0] == ((Q(1, 4), 0, Q(11, 4), 0), Q(11, 4))
    assert records["off_center"][0] == ((Q(25, 64), 0, Q(183, 64), 0), Q(183, 64))
    assert records["duplicate"][1] == ((0, 0, 4, 0), 4)
    assert records["wide"][1] == ((0, 0, 0, 4), 0)
    assert records["narrow"][1] == ((0, 0, 0, 0), 0)
    assert records["floor"][0] == ((0, Q(1, 2**59), 0, 0), 0)
    dense = [parts for name, rows in records.items() if name.startswith("dense")
             for parts, _ in rows]
    assert len(dense) == 64*30 and all(a == c == 0 for a, _, c, _ in dense)
    print("PASS width accounting: exact range, endpoint floor, dependency after rounding, "
          "additional directed width")
    for name, j in [("quadratic", 0), ("off_center", 0), ("duplicate", 1), ("wide", 1),
                    ("narrow", 1), ("floor", 0)]:
        print(f"  {name}: " + ", ".join(str(x) for x in records[name][j][0]))
    print(f"  dense: {sum(b > 0 for _, b, _, _ in dense)} with positive endpoint floor, "
          f"{sum(d > 0 for _, _, _, d in dense)} with additional directed width")
