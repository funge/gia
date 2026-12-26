"""Rational support-face witnesses, independent of the fixed-point selector."""
from fractions import Fraction as Q

from check_dot import decode, rounded_pair
from check_relu import point, word
from check_two_hidden import exact


def factors(data, p):
    # The gradient is linear in the output bias. A unit shift recovers
    # its multiplier even at points where the original residual vanishes.
    e = exact(data, p)[-1]
    a = exact((*data[:-2], word(0), word(0)), p)
    b = exact((*data[:-2], word(1), word(0)), p)
    return e, [Q(y-x) for x, y in zip(a, b, strict=True)]


def choices(a, b, u, v):
    slopes = [s/t for s, t in zip(u, v, strict=True) if t] or [Q(0)]
    for slope in slopes:
        for sign in (-1, 1):
            normal = [sign*(s-slope*t) for s, t in zip(u, v, strict=True)]

            def tip(direction):
                return [int(w > 0 or (not w and direction*t > 0))
                        for w, t in zip(normal, v, strict=True)]

            left, right = tip(-1), tip(1)

            def value(t):
                p = [l+t*(r-l) for l, r in zip(left, right, strict=True)]
                x = a+sum(w*z for w, z in zip(u, p, strict=True))
                y = b+sum(w*z for w, z in zip(v, p, strict=True))
                return x*y, p

            start, end = value(Q(0)), value(Q(1))
            mid = value(Q(1, 2))[0]
            curvature = 2*(start[0]+end[0]-2*mid)
            if curvature:
                t = (start[0]-end[0]+curvature)/(2*curvature)
                if 0 < t < 1:
                    yield value(t)
            yield start
            yield end


def points(data, box, parent, eps):
    x, w, _, u, *_ = data
    n, h, k = len(x), len(w), len(u)
    products = [j*(n+1)+i for j in range(h) for i in range(n)]
    for l in range(k):
        first = h*(n+1)+l*(h+2)
        products.extend([*range(first, first+h), first+h+1])
    lo = [decode(p[0]) for p in box]
    hi = [decode(p[1]) for p in box]
    base, multipliers = factors(data, lo)
    rows = [factors(data, lo[:i]+[hi[i]]+lo[i+1:]) for i in range(n)]
    delta = [a-base for a, _ in rows]
    seen = set()
    for j in products:
        (low, high), min_upper, max_lower = parent[j]
        l, r = decode(low)+eps, decode(high)-eps
        if min_upper <= l and r <= max_lower:
            continue
        v = [b[j]-multipliers[j] for _, b in rows]
        options = list(choices(base, multipliers[j], delta, v))
        for lower in (True, False):
            if (min_upper <= l if lower else r <= max_lower):
                continue
            z, p = (min if lower else max)(options, key=lambda pair: pair[0])
            if (l < z if lower else z < r):
                continue
            raw = []
            for i, t in enumerate(p):
                x = lo[i]+t*(hi[i]-lo[i])
                pair = rounded_pair(x)
                raw.append(min(pair, key=lambda w: (abs(decode(w)-x), w % 2)))
            sample = tuple(map(point, raw))
            if sample not in seen:
                seen.add(sample)
                yield sample
