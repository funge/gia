"""Independent two-dimensional check via line intersections and edge limits."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "hardware"))

from check_box import request_line
from check_dot import decode, rounded_pair
from check_two_hidden import cases, exact, net
from gradient_width import extrema


def edge_ranges(data):
    """Enumerate feasible intersections of pairs of supporting lines.

    Embed smaller inputs in a rectangle with unused coordinates fixed at
    zero. Recover the polynomial on each edge from strictly signed inputs.
    """
    box, w, b, u, d, *_ = data
    n = len(box)
    limits = [tuple(map(decode, row)) for row in box] + [(Q(0), Q(0))]*(2-n)
    (left, right), (bottom, top) = limits
    sides = [(1, 0, -left), (-1, 0, right), (0, 1, -bottom), (0, -1, top)]
    first = [[*map(decode, row), *([0]*(2-n)), decode(bias)]
             for row, bias in zip(w, b, strict=True)]

    def val(line, pt):
        a, b, c = line
        return a*pt[0] + b*pt[1] + c

    def limit(pt, center):
        # Evaluate at distances 1/4, 2/4 and 3/4 towards the center.
        # Extrapolate the quadratic to the edge without evaluating a kink.
        samples = [exact(data, tuple(((4-i)*x+i*y)/4 for x, y in zip(pt, center))[:n])
                   for i in range(1, 4)]
        return [3*a-3*b+c for a, b, c in zip(*samples, strict=True)]

    for signs in product([-1, 1], repeat=len(w)+len(u)):
        second = []
        for row, bias in zip(u, d, strict=True):
            second.append([c + sum(decode(a)*z[i] for a, z, s in zip(row, first, signs) if s > 0)
                           for i, c in enumerate((0, 0, decode(bias)))])
        cuts = [tuple(sign*z for z in line)
                for sign, line in zip(signs, first+second, strict=True)]
        lines = sides + cuts
        vertices = set()
        for (a, b, c), (d1, e, f) in combinations(lines, 2):
            det = Q(a*e-b*d1)
            if det:
                pt = ((b*f-c*e)/det, (c*d1-a*f)/det)
                if all(val(line, pt) >= 0 for line in lines):
                    vertices.add(pt)
        if not vertices:
            continue
        center = tuple(sum(col)/len(vertices) for col in zip(*vertices))
        if any(val(line, center) <= 0 for line in cuts):
            continue
        for line in lines:
            edge = [pt for pt in vertices if val(line, pt) == 0]
            if edge:
                p, q = min(edge), max(edge)
                middle = tuple((x+y)/2 for x, y in zip(p, q))
                samples = [limit(pt, center) for pt in (p, middle, q)]
                yield [extrema(*map(Q, column)) for column in zip(*samples, strict=True)]


def expected(data):
    x, w, b, u, d, v, c, t = data
    if any(decode(a) is None for a in [*b, *d, *v, c, t, *(a for row in x+w+u for a in row)]):
        return "none"
    edges = list(edge_ranges(data))
    if not edges:
        return "none"
    pairs = []
    for col in zip(*edges, strict=True):
        lower = rounded_pair(min(l for l, _ in col))
        upper = rounded_pair(max(u for _, u in col))
        if lower is None or upper is None:
            return "none"
        pairs.append(f"{lower[0]}:{upper[1]}")
    return ",".join(pairs)


def fixtures():
    for name, data in cases():
        if len(data[2])+len(data[4]) <= 4:
            yield name, data
    for name, limits in [("pinned", (-1, 0)), ("one_side", (-1, 1)), ("touch", (0, 1)),
                         ("tiny", (0, 2**-1074)), ("empty", (0, 0))]:
        yield name, net([limits], [(1,)], [0], [(1,)], [0], [1], 0, -1)
    yield "third", net([(0, 1)], [(3,)], [-1], [(1,)], [0], [1], 0, -1)
    yield "oblique", net([(-1, 1)]*2, [(1, 1)], [0], [(1,)], [-0.5], [1], 0, 1)
    yield "correlated", net([(-1, 1)]*2, [(1, 1), (-1, -1)], [0, 0],
                            [(1, 1), (1, -1)], [0, 0], [1, -1], 1, 3)
    rng = random.Random(103)
    for i in range(48):
        def vec():
            return tuple(rng.randint(-3, 3) for _ in range(2))
        box = [(-1, 1), (0, 0) if i%6 == 0 else (-1, 1)]
        yield f"seed{i}", net(box, [vec(), vec()], vec(), [vec(), vec()], vec(), vec(), *vec())


def run(batch):
    rows = subprocess.run(["lake", "env", "lean", "--run", "experiments/activation_boundaries/Main.lean"],
                          cwd=ROOT, input="\n".join(batch)+"\n", text=True, capture_output=True,
                          check=True, timeout=180).stdout.splitlines()
    assert len(rows) == len(batch)
    return rows


if __name__ == "__main__":
    requests, answers = [], []
    for name, data in fixtures():
        row = request_line(data, 0, 0, 0).split()
        requests.append(" ".join(row[1:4]+row[6:]))
        answers.append((name, expected(data)))
    # Independent Lean interpreters for the small reference cases.
    with ThreadPoolExecutor(max_workers=4) as pool:
        batches = [requests[i:i+10] for i in range(0, len(requests), 10)]
        rows = [row for batch in pool.map(run, batches) for row in batch]
    pairs = 0
    for (name, answer), got in zip(answers, rows, strict=True):
        assert got == answer, (name, got, answer)
        if got != "none":
            pairs += len(got.split(","))
    print(f"PASS {len(rows)} boundary requests, {pairs} optimal pairs, {rows.count('none')} unknowns")
