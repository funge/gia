"""Raw binary64 replay of the planar support sweep for check_box."""
from check_adaptive import decoded
from check_dot import decode
from check_quadratic import bound, meet, plus, quotient, sweep
from check_refinement import Unknown, hull, mul, point, sub, word


def pin(pair, slope, upper):
    lo, hi = decoded(slope)
    if lo > 0:
        return point(pair[int(upper)])
    if hi < 0:
        return point(pair[int(not upper)])
    return pair


def project(box, g, residual, ratio, upper):
    face = [pin(pair, a, upper) for pair, a in zip(box, residual[:-1], strict=True)]
    t, c = bound(face, g), bound(face, residual)
    # Replay the scalar quadratic client, including monotonicity tests.
    f1, g1 = (ratio, c), (point(word(1)), point(0))
    a, b = bound([t], f1), bound([t], g1)
    lo, hi = decoded(plus(mul(ratio, b), mul(g1[0], a)))
    if lo < 0 < hi:
        return sweep([t], f1, g1)

    def at(ti):
        return mul(bound([point(ti)], f1), bound([point(ti)], g1))

    l, r = t if lo >= 0 else reversed(t)
    return at(l)[0], at(r)[1]


def tighten(box, p, f, g):
    if g is None or decode(p[0]) == decode(p[1]):
        return p
    result = None
    try:
        for u, v in reversed(list(zip(f[:-1], g[:-1], strict=True))):
            if decoded(v) == (0, 0):
                continue
            ratio = quotient(u, v)
            residual = tuple(sub(a, mul(ratio, b)) for a, b in zip(f, g, strict=True))
            pair = hull(*(project(box, g, residual, ratio, side) for side in (False, True)))
            result = pair if result is None else hull(pair, result)
    except Unknown:
        return p
    return p if result is None else meet(p, result)
