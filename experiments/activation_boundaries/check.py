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
        stable = all(val(line, pt) > 0 for pt in product(*limits) for line in cuts)
        for line in lines:
            edge = [pt for pt in vertices if val(line, pt) == 0]
            if edge:
                p, q = min(edge), max(edge)
                middle = tuple((x+y)/2 for x, y in zip(p, q))
                samples = [limit(pt, center) for pt in (p, middle, q)]
                yield signs, stable, [extrema(*map(Q, column)) for column in zip(*samples, strict=True)]


def expected(data):
    x, w, b, u, d, v, c, t = data
    if any(decode(a) is None for a in [*b, *d, *v, c, t, *(a for row in x+w+u for a in row)]):
        return "invalid", "none"
    if any(decode(a) > decode(b) for a, b in x):
        return "invalid", "none"
    edges = []
    masks = set()
    stable = False
    for signs, whole, edge in edge_ranges(data):
        masks.add(signs)
        stable |= whole
        edges.append(edge)
    if not edges:
        return "0", "none"
    tag = "stable" if stable else str(len(masks))
    pairs = []
    for col in zip(*edges, strict=True):
        lower = rounded_pair(min(l for l, _ in col))
        upper = rounded_pair(max(u for _, u in col))
        if lower is None or upper is None:
            return tag, "none"
        pairs.append(f"{lower[0]}:{upper[1]}")
    return tag, ",".join(pairs)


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


def request(data):
    row = request_line(data, 0, 0, 0).split()
    return " ".join(row[1:4]+row[6:])


def run(batch, args=()):
    cmd = ["lake", "env", "lean", "--run", "experiments/activation_boundaries/Main.lean"]
    if args:
        cmd.extend(["--", *args])
    result = subprocess.run(cmd, cwd=ROOT, input="\n".join(batch)+"\n", text=True,
                            capture_output=True, timeout=180)
    assert result.returncode == 0, result.stderr
    rows = result.stdout.splitlines()
    assert len(rows) == len(batch)
    return rows


def repeated():
    """Twelve identical first neurons and twelve identity rows.

    Only the first readout weight is nonzero. For a = max(0,x) the
    residual is a-1 and every output weight derivative is a²-1.
    """
    n = 12
    identity = [[int(i == j) for i in range(n)] for j in range(n)]
    data = net([(-1, 1)], [(1,)]*n, [0]*n, identity, [1]*n, [1]+[0]*(n-1), 0, 2)
    # First weight and first row of U have active-side product x(x-1).
    lower = [Q(-1, 4), -1] + [0]*(2*n-2)
    lower += [Q(-1, 4)]*n + [-1, -1] + ([0]*(n+1)+[-1])*(n-1) + [-1]
    answer = ",".join(f"{rounded_pair(q)[0]}:0" for q in lower)
    return request(data), "2 " + answer


def subtree_cases():
    # The left subtree covers all derivatives on the right. The first
    # case skips a first-layer cut, the second a second-layer cut.
    yield "first_split", net([(-2, 2)], [(1,), (-1,), (1,)], [-1, 0, 0],
                             [(0, 1, -1)], [-0.5], [1], 1, 0)
    for name, right in [("second_split", 2), ("one_escape", 3)]:
        yield name, net([(-2, right)], [(-1,), (1,)], [0, 0], [(1, 1)], [-1], [0], 1, 0)
    yield "no_seed", net([(-2, 2)], [(1,), (1,)], [-1, 0], [(0, 1)], [0], [0], 1, 0)

    # The first-layer cut leaves one output live into the second layer.
    yield "across_layers", net([(-2, 2)], [(1,), (1,)], [-1, 0], [(0, 1)], [-0.5], [0], 1, 0)
    # The output for threshold 3/4 is retired inside (0,1/2) but
    # must be live again in the sibling that attains its maximum.
    yield "siblings", net([(-1, 1)], [(1,)], [2], [(1,)]*4, [-2.25, -2.75, -2.5, -2],
                          [0]*4, 1, 0)

    # The two copies of max(0,x) cancel before the first second-layer ReLU.
    yield "shared_inputs", net([(-2, 2)], [(1,), (-1,), (1,)], [0]*3,
                               [(1, 0, -1), (1, 1, 0)], [0.5, -1], [0, 0], 1, 0)
    # Two active second neurons cancel in the residual. Every derivative
    # is zero even though a third second neuron still crosses.
    yield "shared_error", net([(-2, 2)], [(1,)], [0], [(1,)]*3, [1, 1, -1], [1, -1, 0], 0, 0)
    # The residual depends on y alone. In the first delta the two
    # opposite multiples of this variable residual cancel.
    yield "shared_delta", net([(-1, 1)]*2, [(1, 0), (0, 1)], [2, 0],
                              [(1, 0), (1, 0), (0, 1)], [1]*3, [1, -1, 1], 0, 0)

    # On both sides of zero dv[0] = |x|(|x|-1). Both endpoint
    # products vanish, but the interior minimum is -1/4.
    yield "folded_product", net([(-1, 1)], [(-1,), (1,)], [0, 0],
                                [(1, 1), (1, 1)], [0, -0.5], [1, 0], -1, 0)

    # In the final rectangle x > 5/8, y < 1, earlier witnesses
    # cover both x(x-1) and (x-5/8)(x-1). The cut y=1/4 is redundant.
    yield "quadratic_skip", net([(0, 1), (0, 2)], [(1, 0), (0, 1)], [0, 0],
                                [(1, 0), (0, 1), (0, -1), (1, 0)],
                                [0, -0.25, 1, -0.625], [1, 0, 0, 0], -1, 0)


def symmetric():
    """One skipped split removes eleven strict regions.

    The residual is 1. Only the output weight derivatives vary,
    each ranging from zero to 11-j for thresholds j = 1,...,10.
    """
    data = net([(-11, 11)], [(-1,), (1,)], [0, 0], [(1, 1)]*10,
               list(range(-1, -11, -1)), [0]*10, 1, 0)
    pairs = ["0:0"]*4
    for j in range(1, 11):
        pairs.extend(["0:0"]*3 + [f"0:{rounded_pair(11-j)[1]}"])
    one = rounded_pair(1)[0]
    return request(data), "22 " + ",".join(pairs + [f"{one}:{one}"])


def check(mode, order=None, *, selection=None, early=False, direct=False, reuse=False, weights=False):
    adaptive = mode != "exhaustive"
    prune = mode == "pruned"
    choose = mode == "adaptive-pruning"
    quadratic = mode == "quadratic" or choose
    shared = mode == "affine" or quadratic
    selective = mode == "selective" or shared
    subtree = mode == "subtree" or selective
    requests, answers = [], []
    for name, data in [*fixtures(), *(subtree_cases() if subtree else ())]:
        tag, pairs = expected(data)
        requests.append(request(data))
        answers.append((name, tag + " " + pairs if adaptive else pairs))
    if adaptive:
        row, answer = repeated()
        requests.append(row)
        answers.append(("repeated", answer))
    if subtree:
        row, answer = symmetric()
        requests.append(row)
        answers.append(("symmetric", answer))
    flags = ([order] if order else []) + ([selection] if selection else [])
    if early:
        flags.append("--retire-inactive")
    if direct:
        flags.append("--zero-leaves")
    if reuse:
        flags.append("--reuse-biases")
    if weights:
        flags.append("--reuse-weights")
    args = ("--" + mode, *flags, "--profile") if adaptive else ()
    # Keep each independent Lean process small.
    with ThreadPoolExecutor(max_workers=4) as pool:
        batches = [requests[i:i+10] for i in range(0, len(requests), 10)]
        rows = [row for batch in pool.map(lambda bs: run(bs, args), batches) for row in batch]
    pairs = unknowns = stable = regions = 0
    leaves = splits = pruned = zeros = finished = 0
    capacity = requested = executed = direct_zeros = seed_zeros = 0
    scaled = scans = shared_weights = column_searches = 0
    eligible = tried = retired = active_leads = reordered = 0
    jobs = skipped = possible = tested = solved = 0
    for line, (name, answer), got in zip(requests, answers, rows, strict=True):
        if subtree:
            tag, output = got.split()
            if tag not in ("invalid", "stable"):
                visited, expanded, removed, *work = map(int, tag.split(":"))
                hits = initial = biases = passes = uses = columns = 0
                if weights:
                    columns = work.pop()
                    uses = work.pop()
                    shared_weights += uses
                    column_searches += columns
                if reuse:
                    passes = work.pop()
                    biases = work.pop()
                    scaled += biases
                    scans += passes
                if direct:
                    initial = work.pop()
                    hits = work.pop()
                    assert 0 <= initial <= hits
                    direct_zeros += hits
                    seed_zeros += initial
                done = 0
                if early:
                    done = work.pop()
                    dropped = work.pop()
                    assert 0 <= done <= dropped
                    zeros += dropped
                    finished += done
                if selection:
                    changed = work.pop()
                    assert 0 <= changed <= expanded
                    reordered += changed
                if order:
                    leads = work.pop()
                    assert 0 <= leads <= expanded
                    if order == "--active-first":
                        assert leads == expanded
                    active_leads += leads
                if selective or early or direct or reuse or weights:
                    if choose:
                        work, decisions = work[:2], work[2:]
                        candidates, attempts, wins = decisions
                        assert 0 <= wins <= attempts <= candidates
                        eligible += candidates
                        tried += attempts
                        retired += wins
                        expected_decisions = {
                            "first_split": [3, 0, 0],
                            "folded_product": [13, 7, 7],
                            "quadratic_skip": [16, 10, 7],
                            "shared_delta": [11, 5, 0],
                        }
                        if not flags and name in expected_decisions:
                            assert decisions == expected_decisions[name], (name, decisions)
                    incoming, ran = work
                    n, h, k = map(int, line.split()[:3])
                    size = h*(n+1) + k*(h+2) + 1
                    assert 0 <= passes <= visited and passes <= biases <= passes*(h+k+1)
                    assert 0 <= columns <= min((n+h)*visited, ran)
                    assert 2*columns <= uses <= max(h,k)*columns
                    independent = ran + uses - columns
                    assert 0 <= initial <= size
                    assert (size if visited else 0) <= independent + hits + biases <= incoming <= size*visited
                    assert independent + biases >= (size - initial if visited else 0)
                    if not selective:
                        assert independent + hits + biases == incoming
                    capacity += size*visited
                    requested += incoming
                    executed += ran
                    expected_work = {
                        "one_escape": [20, 11],
                        "across_layers": [12, 11],
                        "siblings": [27, 25],
                        "symmetric": [495, 100],
                        "folded_product": [34, 20] if quadratic else [36, 28],
                        "quadratic_skip": [35, 31] if quadratic else [52, 48],
                        "shared_inputs": [34, 18] if shared else [36, 20],
                        "shared_error": [12, 12] if shared else [32, 31],
                        "shared_delta": [38, 35] if shared else [38, 38],
                    }
                    if not flags and name in expected_work:
                        assert work == expected_work[name], (name, work)
                else:
                    assert not work
                count = int(answer.split()[0])
                assert visited <= count and visited + removed + done <= expanded + 1
                if not removed and not done:
                    assert visited == count
                stats = visited, expanded, removed
                if early or direct or reuse or weights:
                    if name == "no_seed":
                        assert visited > 0 and done == 0
                elif selection:
                    if name == "repeated":
                        assert changed == 0  # Equal scores keep descending order.
                elif order:
                    seed = order == "--active-seed"
                    expected_order = {
                        "one_escape": (2, 2, 1, 2, 9),
                        "folded_product": (4, 3, 0, 2 if seed else 3, 19 if seed else 20),
                        "quadratic_skip": (6, 5, 0, 3 if seed else 5, 37 if seed else 41),
                        "symmetric": (11, 11, 1, 2 if seed else 11, 54 if seed else 90),
                    }
                    if name in expected_order:
                        assert (*stats, leads, ran) == expected_order[name], (name, tag)
                else:
                    if name in ("first_split", "second_split"):
                        assert stats == (2, 2, 1)
                    if name == "one_escape":
                        assert stats == (4, 3, 0)
                    if name == "shared_inputs":
                        assert stats == ((2, 2, 1) if shared else (4, 3, 0))
                    if name == "shared_error":
                        assert stats == ((1, 1, 1) if shared else (3, 2, 0))
                    if name == "quadratic_skip":
                        assert stats == ((4, 4, 1) if quadratic else (6, 5, 0))
                    if name == "no_seed":
                        assert stats == (2, 2, 0)
                    if name == "symmetric":
                        assert stats == (11, 11, 1)
                leaves += visited
                splits += expanded
                pruned += removed
                got = f"{count} {output}"
        if prune:
            tag, output = got.split()
            if tag not in ("invalid", "stable"):
                count, skip, total, tests, solves = map(int, tag.split(":"))
                got = f"{count} {output}"
                n, h, k = map(int, line.split()[:3])
                size = h*(n+1) + k*(h+2) + 1
                assert 0 <= skip <= size*count and 0 <= solves <= tests <= total
                if name == "oblique":
                    assert (count, skip, total, tests, solves) == (3, 19, 84, 6, 4)
                jobs += size*count
                skipped += skip
                possible += total
                tested += tests
                solved += solves
        assert got == answer, (name, got, answer)
        if adaptive:
            tag, got = got.split()
            stable += tag == "stable"
            if tag.isdigit():
                regions += int(tag)
        if got == "none":
            unknowns += 1
        else:
            pairs += len(got.split(","))
    label = " ".join([mode, *flags])
    print(f"PASS {len(rows)} {label} requests, {pairs} optimal pairs, {unknowns} unknowns")
    if prune:
        print(f"Skipped {skipped}/{jobs} region-coefficient pairs, "
              f"tested {tested}/{possible} segments, solved {solved} quadratics")
    if subtree:
        print(f"PASS {stable} direct sweeps, visited {leaves}/{regions} strict regions, "
              f"expanded {splits} splits, pruned {pruned} subtrees")
        if early:
            assert zeros > 0
            print(f"Retired {zeros} inactive coordinates, finished {finished} children early")
        if selective or early or direct or reuse or weights:
            print(f"Of {capacity} coordinates in visited regions, {requested} reached leaves "
                  f"and {executed} required exact search")
        if weights:
            assert 0 < column_searches < shared_weights
            print(f"Scaled {shared_weights} weights from {column_searches} column searches")
        if reuse:
            assert 0 < scans < scaled
            print(f"Scaled {scaled} biases from {scans} residual scans")
        if direct:
            assert 0 < seed_zeros < direct_zeros
            print(f"Supplied {direct_zeros} zeros directly, including {seed_zeros} at first leaves")
        if order:
            print(f"Active side first on {active_leads}/{splits} expanded splits")
        if selection:
            assert reordered > 0
            print(f"Selected a different boundary on {reordered}/{splits} expanded splits")
        if choose:
            print(f"Refined {tried}/{eligible} eligible coordinates, retired {retired}")
    elif adaptive:
        print(f"PASS {stable} direct sweeps, {regions} strict regions from subdivision")


def check_selection():
    """Changing the first cut can help or hurt depending on which side runs first."""
    data = net([(-4, 4)], [(1,)]*4, [2, 0, -2, -3], [(0,)*4], [1], [0], 1, 0)
    count, answer = expected(data)
    assert count == "5"
    for flags, profile in [
        ((), "5:4:0:75:15"),
        (("--balanced",), "2:2:1:30:15:1"),
        (("--active-first",), "1:1:1:15:15:1"),
        (("--active-first", "--balanced"), "3:3:1:45:15:3:2"),
    ]:
        [row] = run([request(data)], ("--affine", *flags, "--profile"))
        assert row == f"{profile} {answer}", (flags, row)
    print("PASS all four first-layer cut and side combinations")


def check_witness_selection():
    """The witness from x > 0 lets us prune the remaining cut at -1/2."""
    data = net([(-3, 3)], [(1,)], [4], [(-1,), (1,), (1,)], [3, -3.5, -4], [0]*3, 1, 0)
    count, answer = expected(data)
    assert count == "4"
    for flags, profile in [
        (("--active-first",), "4:3:0:16:14:3"),
        (("--active-first", "--witness-aware"), "2:2:1:14:14:2:1"),
        (("--active-seed", "--witness-aware"), "4:3:0:16:14:1:1"),
    ]:
        [row] = run([request(data)], ("--affine", *flags, "--profile"))
        assert row == f"{profile} {answer}", (flags, row)
    print("PASS witness-aware selection after the first strict leaf")


def check_retirement():
    """Check both layers and a zero that extends the active-side range."""
    data = [
        net([(-1, 1)], [(1,)], [0], [(1,)], [1], [0], 1, 0),
        net([(-1, 1)], [(1,)], [2], [(1,)], [-2], [0], 1, 0),
        net([(-1, 1)], [(1,)], [2], [(1,)], [-2], [1], 1, 0),
        dict(subtree_cases())["across_layers"],
    ]
    args = ("--affine", "--active-first", "--retire-inactive", "--profile")
    rows = run([request(m) for m in data], args)
    counts = ["2:1:0:9:6:1:3:0", "2:1:0:9:6:1:3:0",
              "2:1:0:11:9:1:1:0", "3:3:0:11:10:3:12:1"]
    for m, row, tag in zip(data, rows, counts, strict=True):
        assert row == f"{tag} {expected(m)[1]}", row
    print("PASS inactive zeros in both layers, including a child with no jobs left")


def check_zero_leaves():
    """Direct evaluation at the first leaf, and a later missing zero."""
    data = [dict(subtree_cases())["shared_error"],
            net([(-1, 1)], [(1,)], [2], [(1,)], [-2], [1], 1, 0)]
    flags = ("--affine", "--active-first", "--retire-inactive", "--zero-leaves", "--profile")
    rows = run([request(m) for m in data], flags)
    profiles = ["3:2:0:26:0:2:10:0:12:12", "2:1:0:11:6:1:1:0:3:0"]
    for m, row, tag in zip(data, rows, profiles, strict=True):
        assert row == f"{tag} {expected(m)[1]}", row
    print("PASS exact cancellation at the first leaf and new zero endpoints later")


def check_xor():
    """The ReLU XOR fixture from tests/XorNetworks.lean, in binary64."""
    def model(box, target):
        return net(box, [(1, 1), (1, 1)], [-0.5, -1.5], [(1, 1), (0, 1)],
                   [1, 1], [2, -8], 6, target)

    boxes = [model([(v-1/32, v+1/32) for v in bits], bits[0] ^ bits[1])
             for bits in product((0, 1), repeat=2)]
    boxes.append(model([(0, 1), (0, 1)], 1))
    args = ("--subtree", "--zero-leaves", "--reuse-biases", "--reuse-weights", "--profile")
    for i, (m, row) in enumerate(zip(boxes, run(list(map(request, boxes)), args), strict=True)):
        tag, answer = row.split()
        assert answer == expected(m)[1] and answer != "none"
        if i < 4:
            assert tag == "stable"
        else:
            fields = list(map(int, tag.split(":")))
            assert fields[0] == 3 and fields[-2:] == [10, 5], fields
            # The second column of U shares e*a₂. At x₁+x₂=13/8
            # its two signed multiples hit opposite interior extrema.
            pairs = [tuple(decode(int(w)) for w in pair.split(":"))
                     for pair in answer.split(",")]
            assert pairs[7] == (-1, Q(1, 8)) and pairs[11] == (Q(-1, 2), 4)
    print("PASS XOR gradients on four neighborhoods and the crossing unit square")


def check_plain():
    """Exercise the proved evaluator without the driver's work counters."""
    data = dict(fixtures())
    data["cross_overflow"] = net([(-1, 1)], [(1,)], [0], [(1,)], [1],
                                 [float.fromhex("0x1.fffffffffffffp1023")], 0, 0)
    names = ["quadratic", "oblique", "correlated", "pinned", "third", "tiny",
             "cross_overflow", "reversed", "nan"]
    assert expected(data["cross_overflow"]) == ("2", "none")
    data.update(subtree_cases())
    names.extend(name for name, _ in subtree_cases())
    modes = ("--pruned", "--subtree", "--selective", "--affine", "--quadratic", "--adaptive-pruning")
    schedules = [("--adaptive-pruning", order) for order in ("--active-first", "--active-seed")]
    schedules.extend([("--subtree", "--balanced"), ("--adaptive-pruning", "--active-seed", "--balanced")])
    schedules.extend([("--affine", "--witness-aware"),
                      ("--adaptive-pruning", "--active-seed", "--witness-aware")])
    schedules.extend([("--selective", "--retire-inactive"),
                      ("--quadratic", "--active-seed", "--balanced", "--retire-inactive"),
                      ("--adaptive-pruning", "--active-first", "--witness-aware", "--retire-inactive")])
    schedules.extend([("--subtree", "--zero-leaves"),
                      ("--adaptive-pruning", "--active-seed", "--witness-aware",
                       "--retire-inactive", "--zero-leaves")])
    schedules.extend([("--subtree", "--reuse-biases"),
                      ("--adaptive-pruning", "--active-seed", "--witness-aware",
                       "--retire-inactive", "--zero-leaves", "--reuse-biases")])
    schedules.extend([("--subtree", "--reuse-weights"),
                      ("--adaptive-pruning", "--active-seed", "--witness-aware",
                       "--retire-inactive", "--zero-leaves", "--reuse-biases", "--reuse-weights")])
    for args in [(mode,) for mode in modes] + schedules:
        rows = run([request(data[name]) for name in names], args)
        for name, row in zip(names, rows, strict=True):
            assert row == expected(data[name])[1], (name, row)
        print(f"PASS {len(rows)} unprofiled {args} checks, including crossing overflow")


if __name__ == "__main__":
    check_xor()
    check("subtree", "--active-first", weights=True)
    check("affine", "--active-first", early=True, direct=True, reuse=True, weights=True)
    check("subtree", "--active-first", reuse=True)
    check("affine", "--active-first", early=True, direct=True, reuse=True)
    check_zero_leaves()
    check("affine", "--active-first", direct=True)
    check("subtree", "--active-first", early=True, direct=True)
    check_retirement()
    check("affine", "--active-first", early=True)
    check("subtree", "--active-first", early=True)
    check("affine", "--active-first", selection="--witness-aware")
    check("affine", "--active-first", selection="--balanced")
    check("adaptive-pruning", "--active-first")
    check("adaptive-pruning", "--active-seed")
    check("adaptive-pruning")
    check("quadratic")
    check("affine")
    check("selective")
    check("subtree")
    check_selection()
    check_witness_selection()
    check_plain()
    check("pruned")
    check("adaptive")
    check("exhaustive")
