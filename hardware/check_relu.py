"""Qualify the compiled binary64 ReLU forward pass with exact rational oracles."""
import random
import struct
import subprocess
import sys

from check_dot import INF, MAX, SIGN, add, decode, reference


def word(x):
    return int.from_bytes(struct.pack(">d", x), "big")


def model(inputs, rows, biases, weights, bias):
    return (tuple(tuple(map(word, a)) for a in inputs),
            tuple(tuple(map(word, r)) for r in rows),
            tuple(map(word, biases)), tuple(map(word, weights)), word(bias))


def point(w):
    return w, w


def affine(box, row, bias):
    dot, _ = reference(list(zip(map(point, row), box)))
    return None if dot is None else add(dot, point(bias))


def exact_affine(box, row, bias):
    terms = [sorted((decode(w)*a, decode(w)*b)) for (a, b), w in zip(box, row)]
    return tuple(decode(bias) + sum(term[i] for term in terms) for i in (0, 1))


def oracle(net):
    X, W, B, V, C = net
    values = [*B, *V, C, *(w for row in W for w in row), *(v for a in X for v in a)]
    if any(decode(w) is None for w in values) or any(decode(a)>decode(b) for a,b in X):
        return None, None
    rounded_hidden, exact_hidden = [], []
    zero = word(0)
    for row, b in zip(W, B):
        a = affine(X, row, b)
        if a is None:
            return None, None
        # The native max selects its right operand on a tie.
        rounded_hidden.append(tuple(w if decode(w) >= 0 else zero for w in a))
        exact_hidden.append(tuple(max(0,q) for q in
                                  exact_affine([tuple(map(decode,a)) for a in X], row, b)))
    return affine(rounded_hidden, V, C), exact_affine(exact_hidden, V, C)


def cases():
    tiny = float.fromhex("0x0.0000000000001p-1022")
    big = float.fromhex("0x1.fffffffffffffp1023")
    basic = model([(-1, 2)], [(2,)], [-1], [3], 1)
    cs = [
        ("crossing", basic),
        ("negative", model([(-4, -1)], [(1,)], [0], [2], 3)),
        ("signed_zero", model([(-0.0, 0.0)], [(-0.0,)], [-0.0], [-2], -0.0)),
        ("empty_hidden", model([(1, 2)], [], [], [], 7)),
        ("empty_input", model([], [(), ()], [2, -3], [4, 5], -1)),
        ("correlated", model([(-1, 1)], [(1,), (1,)], [0, 0], [1, -1], 0)),
        ("subnormal", model([(tiny, tiny)], [(0.5,)], [0], [1], 0)),
        ("negative_subnormal", model([(-tiny, -tiny)], [(0.5,)], [0], [1], 0)),
        ("bias_after_dot", model([(1,1), (1,1)], [(1,2**-53)], [-1], [1], 0)),
        ("product_overflow", model([(big, big)], [(2,)], [0], [0], 0)),
        ("hidden_bias_overflow", model([(big, big)], [(1,)], [big], [0], 0)),
        ("output_overflow", model([], [()], [big], [2], 0)),
        ("output_bias_overflow", model([], [()], [big], [1], big)),
        ("reversed", model([(tiny*2, tiny)], [(1,)], [0], [1], 0)),
    ]
    for tag, w in (("inf", INF), ("nan", INF|1), ("neg_inf", SIGN|INF)):
        x, A, b, v, c = basic
        cs.extend([
            (tag+"_input", (((w, x[0][1]),), A, b, v, c)),
            (tag+"_weight", (x, ((w,),), b, v, c)),
            (tag+"_hidden_bias", (x, A, (w,), v, c)),
            (tag+"_output_weight", (x, A, b, (w,), c)),
            (tag+"_output_bias", (x, A, b, v, w)),
        ])
    rng = random.Random(20261211)
    pool = [-3, -1, -tiny, -0.0, 0, tiny, 2**-53, 0.5, 1, 3]
    for k in range(72):
        n, h = rng.randrange(5), rng.randrange(5)
        cs.append((str(k), model(
            [sorted(rng.choices(pool,k=2)) for _ in range(n)],
            [rng.choices(pool,k=n) for _ in range(h)],
            rng.choices(pool,k=h), rng.choices(pool,k=h), rng.choice(pool))))
    return cs


def check(exe):
    requests = [(mode,name,net) for mode in range(4) for name,net in cases()]
    lines = []
    for mode, _, (x,w,b,v,c) in requests:
        lines.append(" ".join(map(str,[mode,len(x),len(w),
            *(u for a in x for u in a), *(u for r in w for u in r),*b,*v,c])))
    result = subprocess.run([exe,"--relu"],input="\n".join(lines)+"\n",text=True,
                            capture_output=True,check=False,timeout=120)
    output = result.stdout.splitlines()
    assert result.returncode == 0 and len(output) == len(requests), (len(output),result.stderr)
    successes = denormals = 0
    seen = {}
    for (mode,name,net), line in zip(requests,output):
        tag, out, env, status = line.split()
        assert (tag,env) == ("RELU","restored") and status in ("clean","denormal"), line
        denormals += status == "denormal"
        got = None if out == "none" else tuple(int(w) for w in out.split(":"))
        expected, real_ref = oracle(net)
        assert got == expected, (mode,name,got,expected)
        if got is not None:
            successes += 1
            assert decode(got[0]) <= real_ref[0] <= real_ref[1] <= decode(got[1]), (mode,name)
        seen[mode,name] = None if got is None else tuple(map(decode,got))
    assert seen[0,"crossing"] == (1, 10)
    assert seen[0,"correlated"] == (-1, 1)
    assert seen[0,"bias_after_dot"] == (0, decode(word(2**-52)))
    assert seen[0,"subnormal"] == (0, decode(1))
    assert seen[0,"hidden_bias_overflow"] is None
    assert seen[0,"empty_hidden"] == (7,7)
    for bad in ("0 1 1 1\n", "4 0 0 0\n", "0 0 100 0\n"):
        p = subprocess.run([exe,"--relu"],input=bad,text=True,capture_output=True,timeout=10)
        assert p.returncode != 0 and not p.stdout, bad
    print(f"PASS ReLU forward: {len(requests)} calls, {successes} enclosures, "
          f"{len(requests)-successes} unknowns, {denormals} extra denormal flags")


if __name__ == "__main__":
    check(sys.argv[1])
