"""Raw-word replay of the optional quadratic pass for check_box."""
from functools import lru_cache

from check_adaptive import decoded
from check_dot import SIGN, add, decode, rounded_pair
from check_refinement import Unknown, hull, mul, point, require, select, sub, word


def plus(a, b):
    return require(add(a, b))


@lru_cache(None)
def quotient(a, b):
    lo, hi = decoded(b)
    if lo <= 0 <= hi:
        raise Unknown
    corners = []
    for x in a:
        for y in b:
            neg = bool((x ^ y) & SIGN)
            corners.append(require(rounded_pair(decode(x)/decode(y), neg, neg)))
    return hull(hull(*corners[:2]), hull(*corners[2:]))


def parabola(a, b, u, v, interval):
    def endpoint(t):
        return mul(plus(a, mul(u, point(t))), plus(b, mul(v, point(t))))

    ends = hull(*map(endpoint, interval))
    curvature = mul(u, v)
    if decoded(curvature) == (0, 0):
        return ends
    delta = sub(mul(u, b), mul(v, a))
    half = mul(point(word(0.5)), delta)
    low, high = mul(half, half)
    numerator = sub(point(0), (select(0, low, False), high))
    return hull(ends, quotient(numerator, curvature))


def bound(box, form):
    total = point(0)
    for a, b in zip(form[:-1], box, strict=True):
        total = plus(total, mul(a, b))
    return plus(total, form[-1])


def sweep(box, f, g):
    varying = [i for i, (a, b) in enumerate(box) if decode(a) < decode(b)]
    if not varying:
        raise Unknown
    i = next((i for i in varying if any(decoded(f[i])) and any(decoded(g[i]))), varying[0])
    rest = list(box)
    rest[i] = point(0)
    return parabola(bound(rest, f), bound(rest, g), f[i], g[i], box[i])


def meet(p, q):
    return select(p[0], q[0], False), select(p[1], q[1], True)


def face(box, f, g):
    p = mul(bound(box, f), bound(box, g))
    try:
        return meet(p, sweep(box, f, g))
    except Unknown:
        return p


def tighten(box, p, f, g):
    if g is None or decode(p[0]) == decode(p[1]):
        return p
    try:
        a, b = bound(box, f), bound(box, g)
        left, right = [], []
        pinned = False
        for (l, r), u, v in zip(box, f[:-1], g[:-1], strict=True):
            lo, hi = decoded(plus(mul(u, b), mul(v, a)))
            if lo >= 0 or hi <= 0:
                pinned = True
                if lo < 0:
                    l, r = r, l
                left.append(point(l))
                right.append(point(r))
            else:
                left.append((l, r))
                right.append((l, r))
        if pinned:
            return meet(p, (face(left, f, g)[0], face(right, f, g)[1]))
        return meet(p, sweep(box, f, g))
    except Unknown:
        return p
