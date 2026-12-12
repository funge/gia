#!/usr/bin/env python3
"""Exact raw-bit oracle through the compiled Lean shared traversal; no host FP math."""
import random
import subprocess
import sys
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Qualification requires Python assertions enabled")


def decode(w, eb, fb, bias):
    if not 0 <= w < 1 << (1+eb+fb):
        return None
    e = (w >> fb) & ((1 << eb)-1)
    if e == (1 << eb)-1:
        return None
    f = w & ((1 << fb)-1)
    n = f if e == 0 else (1 << fb)+f
    k = (1-bias if e == 0 else e-bias)-fb
    return (-1 if w >> (eb+fb) else 1) * n * Q(2)**k


def half(w): return decode(w,5,10,15)
def single(w): return decode(w,8,23,127)
MAX = 0x7f7fffff


def positive_round(q):
    l, u = 0, MAX
    if q > single(MAX): return MAX, None
    while l < u:
        m = (l+u+1)//2
        if single(m) <= q: l = m
        else: u = m-1
    return l, l if single(l) == q else l+1


def rounded(q):
    if q == 0: return 0,0  # zero sign is checked separately only where defined
    l,u = positive_round(abs(q))
    if u is None: return None
    return (l,u) if q > 0 else (u | 0x80000000, l | 0x80000000)


def expected(op,a,b):
    trace=[]
    if op == 'product':
        x,y=half(a[0]),half(b[0])
        if x is None or y is None: return None,trace
        r=rounded(x*y)
        assert r is not None and single(r[0]) == x*y == single(r[1])
        sign=((a[0]^b[0])&0x8000)<<16
        return (sign,sign) if x*y == 0 else r,trace
    if op == 'add':
        x,y=single(a[0]),single(b[0])
        return (None if x is None or y is None else rounded(x+y)),trace
    lo=hi=0
    for av,bv in zip(a,b):
        trace.append(f'p:{av}:{bv}')
        p,_=expected('product',[av],[bv])
        if p is None: return None,trace
        pw=p[0]
        trace.append(f'a:{lo}:{pw}')
        r=rounded(single(lo)+single(pw))
        if r is None: return None,trace
        # directed add chooses -0 below and +0 above for exact cancellation
        nl=0x80000000 if single(lo)+single(pw)==0 else r[0]
        if single(lo)==0 and single(pw)==0 and (lo>>31)==(pw>>31): nl=lo
        trace.append(f'a:{hi}:{pw}')
        r=rounded(single(hi)+single(pw))
        if r is None: return None,trace
        nh=0 if single(hi)+single(pw)==0 else r[1]
        if single(hi)==0 and single(pw)==0 and (hi>>31)==(pw>>31): nh=hi
        lo,hi=nl,nh
    return (lo,hi),trace


def main():
    cases=[('dot',[],[]),('dot',[0x7bff,1,0xfbff],[0x7bff,1,0x7bff]),
           ('dot',[0x7bff,0xfbff,1],[0x7bff,0x7bff,1])]
    edges=[0,0x8000,1,0x8001,0x3ff,0x400,0x401,0x3c00,0xbc00,0x7bff,0xfbff]
    for a in edges:
        for b in edges: cases.extend([('product',[a],[b]),('dot',[a],[b])])
    for bad in [0x7c00,0xfc00,0x7e00,0x7c01,65536,0xffffffff]:
        for i in range(3):
            a=[0x3c00]*3;b=a.copy();a[i]=bad
            cases.extend([('dot',a,b),('dot',b,a)])
    for a,b in [(0x7f7fffff,0x7f7fffff),(0xff7fffff,0xff7fffff),
                (0x3f800000,0x33800000),(1,1),(0x80000001,1),
                (0x7fffff,1),(0x800000,0x80000001),(0,0x80000000)]:
        cases.append(('add',[a],[b]))
    for bad in [0x7f800000,0xff800000,0x7fc00000,0x7f800001]:
        cases.extend([('add',[bad],[0]),('add',[0],[bad])])
    rng=random.Random(20261201)
    for _ in range(160):
        n=rng.randrange(1,15)
        a=[rng.randrange(65536) for _ in range(n)]
        b=[rng.randrange(65536) for _ in range(n)]
        cases.append(('dot',a,b))
    # Sweep every half input, paired with deterministic varied finite coefficients.
    for a in range(65536):
        b=(a*40503+97)&65535
        cases.append(('product',[a],[b]))
    lines=[]; refs=[]
    for mode in range(4):
        for op,a,b in cases:
            fmt=lambda xs: ','.join(map(str,xs)) if xs else '-'
            lines.append(f'{op} {mode} {fmt(a)} {fmt(b)}')
            refs.append((op,a,b,*expected(op,a,b)))
    p=subprocess.run([sys.argv[1]],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    outs=p.stdout.splitlines()
    assert len(outs)==len(refs),(len(outs),len(refs),p.stderr)
    success=unknown=calls=0
    for line,(op,a,b,r,trace) in zip(outs,refs):
        result,restored,actual_trace=line.split('|')
        assert restored=='true',(op,a,b,'environment',line)
        assert actual_trace==';'.join(trace),(op,a,b,'trace',line,trace)
        calls+=sum(t.startswith('a:') for t in trace)
        if r is None:
            assert result=='none',(op,a,b,line);unknown+=1;continue
        assert result!='none',(op,a,b,r,line)
        l,u=map(int,result.split(','));success+=1
        assert (single(l),single(u))==(single(r[0]),single(r[1])),(op,a,b,r,line)
        if op=='product': assert (l,u)==r,(a,b,r,line)
        if op=='dot':
            exact=sum((half(x)*half(y) for x,y in zip(a,b)),Q(0))
            assert single(l)<=exact<=single(u)
    # Non-narrowing parser control; no FFI or environment call is entered.
    p=subprocess.run([sys.argv[1]],input='dot 0 4294967296 15360\n',text=True,capture_output=True,check=True)
    assert p.stdout=='parse\n'
    residual=Q(65504)**2+Q(2)**-48-Q(65504)**2
    assert residual==Q(2)**-48
    r,_=expected(*cases[1]);r2,_=expected(*cases[2])
    assert tuple(map(single,r))==(Q(0),Q(256))
    assert tuple(map(single,r2))==(residual,residual)
    print(f'mixed oracle: {len(refs)} cases, {success} bounds, {unknown} unknown; {calls} paired binary32 adds; 4 caller modes/restoration')
    print('cancellation exact 2^-48; fixed-order [0,256]; reordered singleton 2^-48')

if __name__=='__main__': main()
