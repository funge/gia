"""Compiled Lean entry-point qualification, using integer/raw-bit exact arithmetic.
No host floating-point operation is used to construct the directed oracle.
This is empirical FFI/compiler/hardware qualification, not a conformance proof.
"""
from fractions import Fraction as Q
from functools import lru_cache
import subprocess
import sys

SIGN = 1 << 63
MAX = 0x7fefffffffffffff
INF = 0x7ff0000000000000

@lru_cache(None)
def decode(w):
    e, f = (w >> 52) & 2047, w & ((1 << 52)-1)
    if e == 2047:
        return None
    n, k = (f, -1074) if e == 0 else ((1 << 52)+f, e-1075)
    q = Q(n << k) if k >= 0 else Q(n, 1 << -k)
    return -q if w & SIGN else q


def rounded_pair(q, zero_down=False, zero_up=False):
    if q == 0:
        return (SIGN if zero_down else 0, SIGN if zero_up else 0)
    v = abs(q)
    if v > decode(MAX):
        return None  # one directed endpoint is infinite, so paired call fails
    lo, hi = 0, MAX
    while lo < hi:
        mid = (lo+hi+1)//2
        if decode(mid) <= v:
            lo = mid
        else:
            hi = mid-1
    up = lo if decode(lo) == v else lo+1
    return (SIGN | up, SIGN | lo) if q < 0 else (lo, up)


def scalar(kind, a, b):
    x, y = decode(a), decode(b)
    if x is None or y is None:
        return None
    if kind == 'M':
        neg = bool((a ^ b) & SIGN)
        return rounded_pair(x*y, neg, neg)
    same_zero = x == y == 0 and bool(a & SIGN) == bool(b & SIGN)
    return rounded_pair(x+y, bool(a & SIGN) if same_zero else True,
                        bool(a & SIGN) if same_zero else False)


def multiply(a, b):
    corners = [scalar('M', x, y) for x in a for y in b]
    if any(p is None for p in corners):
        return None
    # Match the existing min/max tie policy, including signed zeros.
    lo, hi = corners[0]
    for l, u in corners[1:]:
        lo = lo if decode(lo) <= decode(l) else l
        hi = u if decode(hi) <= decode(u) else hi
    return lo, hi


def add(a, b):
    l, u = scalar('A', a[0], b[0]), scalar('A', a[1], b[1])
    return None if l is None or u is None else (l[0], u[1])


def reference(pairs):
    acc, trace = (0,0), ''
    for a, b in pairs:
        trace += 'M'
        if any(decode(x) is None for x in (*a,*b)) or decode(a[0]) > decode(a[1]) or decode(b[0]) > decode(b[1]):
            return None, trace
        p = multiply(a,b)
        if p is None:
            return None, trace
        trace += 'A'
        acc = add(acc,p)
        if acc is None:
            return None, trace
    return acc, trace or 'empty'


def cases():
    one, half, tiny, neg = 0x3ff0000000000000, 0x3fe0000000000000, 1, SIGN
    eps = 0x3ca0000000000000  # 2^-53
    p = lambda a,b: ((a,a),(b,b))
    c = [('empty', []), ('one', [p(one,one)]),
         ('order_a', [p(one,one),p(eps,one),p(neg|one,one)]),
         ('order_b', [p(one,one),p(neg|one,one),p(eps,one)]),
         ('separate_not_fused', [p(SIGN|0x3ff0000000000002,one),p(0x3ff0000000000001,0x3ff0000000000001)]),
         ('half_subnormal', [p(tiny,half)]), ('negative_half_subnormal', [p(neg|tiny,half)]),
         ('product_overflow', [p(MAX,0x4000000000000000),p(one,one)]),
         ('intermediate_overflow', [p(MAX,one),p(MAX,one),p(neg|MAX,one)]),
         ('late_product_failure', [p(one,one),p(MAX,0x4000000000000000),p(one,one)]),
         ('uncertain', [((neg|one,one),(half,one)), ((tiny,2),(neg|one,half))]),
         ('zero_signs', [((SIGN,0),(SIGN|one,SIGN|half))]),
         ('negative_zeros', [p(SIGN,one)]),
         ('reversed_subnormal', [((2,1),(one,one))]),
         ('reversed_rhs', [((one,one),(one,half))])]
    for slot in range(4):
        for word in (INF, SIGN|INF, INF|0x8000000000000, INF|1):
            words = [one]*4
            words[slot] = word
            c.append((f'nonfinite_{slot}_{word}', [(tuple(words[:2]),tuple(words[2:])),p(one,one)]))
    pool = [0,SIGN,1,SIGN|1,2,SIGN|2,0xfffffffffffff,0x10000000000000,
            half,one,eps,SIGN|one,MAX,SIGN|MAX]
    for i,a in enumerate(pool):
        for j,b in enumerate(pool):
            c.append((f'pair_{i}_{j}',[p(a,b)]))
    # Deterministic finite boxes exercise interval extrema and longer accumulation.
    import random
    rng = random.Random(20261129)
    for k in range(64):
        ps = []
        for _ in range(1+k%5):
            words = [rng.choice(pool) for _ in range(4)]
            a = tuple(sorted(words[:2],key=decode)); b = tuple(sorted(words[2:],key=decode))
            ps.append((a,b))
        c.append((f'box_{k}',ps))
    return c


def check(exe):
    # Invalid protocol must not produce any executed DOT result.
    for bad in ('0 18446744073709551616 0 0 0\n', '0 0 0\n', '4\n'):
        rejected = subprocess.run([exe,'--dot'], input=bad, text=True,
                                  stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
        assert rejected.returncode != 0 and not rejected.stdout, rejected
    cs = cases()
    requests = [(mode,name,pairs) for mode in range(4) for name,pairs in cs]
    lines = [' '.join(map(str,[mode]+[w for a,b in pairs for w in (*a,*b)]))
             for mode,_,pairs in requests]
    proc = subprocess.run([exe,'--dot'], input='\n'.join(lines)+'\n', text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180,check=False)
    outputs = proc.stdout.splitlines()
    assert proc.returncode == 0, (len(outputs), requests[len(outputs)][:2] if len(outputs)<len(requests) else None, proc.stderr)
    assert len(outputs) == len(requests), (len(outputs),len(requests),proc.stderr)
    successes = failures = denormal_changes = 0
    seen = {}
    for (mode,name,pairs),line in zip(requests,outputs):
        tag,result,trace,environment,status = line.split()
        assert status in ("denormal","clean")
        denormal_changes += status == "denormal"
        assert tag == 'DOT' and environment == 'restored', line
        got = None if result == 'none' else tuple(map(int,result.split(':')))
        expected,et = reference(pairs)
        assert (got,trace) == (expected,et), (mode,name,got,expected,trace,et)
        if got is None:
            failures += 1
        else:
            successes += 1
            # Independent exact box image: rounded sequential result encloses it.
            low = high = Q(0)
            for a,b in pairs:
                products = [decode(x)*decode(y) for x in a for y in b]
                low += min(products); high += max(products)
            assert decode(got[0]) <= low <= high <= decode(got[1]), (name,got,low,high)
        seen[mode,name] = got,trace
    assert seen[0,'order_a'] != seen[0,'order_b']
    assert seen[0,'half_subnormal'][0] == (0,1)
    separate = seen[0,'separate_not_fused'][0]
    exact_fused = Q(1,2**104)
    assert decode(separate[0]) == 0 and separate[1] == 0x3cb0000000000000
    assert tuple(map(decode,separate)) != (exact_fused,exact_fused)
    assert rounded_pair(exact_fused)[0] == rounded_pair(exact_fused)[1]
    assert seen[0,'product_overflow'] == (None,'M')
    assert seen[0,'intermediate_overflow'] == (None,'MAMA')
    assert seen[0,'late_product_failure'] == (None,'MAM')
    print(f'PASS dot: {len(requests)} compiled traversals ({len(cs)} cases x 4 caller modes), '
          f'{successes} bounds, {failures} unknown; exact raw-bit oracle, image enclosure, traces, environment')
    print(f'DOT x86 denormal-operand status differences recorded: {denormal_changes}; not a full-status preservation claim')
    print(f'DOT separate-vs-fused: decoded [0,2^-52], exact/fused singleton 2^-104; upper word {separate[1]:#x}')
    print(f'DOT order controls: {seen[0,"order_a"]} versus {seen[0,"order_b"]}')

if __name__ == '__main__':
    check(sys.argv[1])
