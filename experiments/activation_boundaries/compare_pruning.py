"""Compare search work and exact outputs on three seeded network families."""
from concurrent.futures import ThreadPoolExecutor
import random

from check import expected, fixtures, net, request, run


MODES = ("--affine", "--quadratic", "--adaptive-pruning")
ORDERS = ("--active-first", "--active-seed")
BASE = "--affine --active-first"
CUTS = (BASE, BASE + " --balanced", BASE + " --witness-aware")
WHOLE = "--subtree --active-first"
EARLY = " --retire-inactive"
RETIRE = (WHOLE, WHOLE + EARLY, BASE + EARLY)
ZERO = " --zero-leaves"
LEAVES = tuple(mode + ZERO for mode in (BASE, *RETIRE))
REUSE = " --reuse-biases"
BIASES = tuple(mode + REUSE for mode in (BASE, WHOLE, *LEAVES))
WEIGHTS = " --reuse-weights"
COLUMNS = tuple(mode + WEIGHTS for mode in (WHOLE, BASE, *BIASES))


def additional_networks():
    """Exercise all four combinations of hidden widths two and three."""
    rng = random.Random(111)

    def vec(size):
        return tuple(rng.randint(-7, 7)/2 for _ in range(size))

    for i in range(96):
        h, k = 2 + i % 2, 2 + (i // 2) % 2
        yield net([(-1, 1), (-0.5, 2)], [vec(2) for _ in range(h)], vec(h),
                  [vec(h) for _ in range(k)], vec(k), vec(k), *vec(2))


def wider_networks():
    """One varying input and three to five neurons per hidden layer."""
    rng = random.Random(114)

    def vec(size):
        return tuple(rng.randint(-5, 5) for _ in range(size))

    for i in range(48):
        h, k = 3 + i % 3, 3 + (i // 3) % 3
        yield net([(-3, 3)], [vec(1) for _ in range(h)], vec(h),
                  [vec(h) for _ in range(k)], vec(k), vec(k), *vec(2))


def compare(networks):
    requests = [request(data) for data in networks]

    def profile(mode):
        rows = []
        args = ("--adaptive-pruning", mode) if mode in ORDERS else tuple(mode.split())
        for i in range(0, len(requests), 12):
            rows.extend(run(requests[i:i+12], (*args, "--profile")))
        return [row.split() for row in rows]

    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {mode: pool.submit(profile, mode) for mode in MODES + ORDERS + CUTS + RETIRE + LEAVES + BIASES + COLUMNS}
        answers = [expected(data)[1] for data in networks]
        rows = {mode: future.result() for mode, future in futures.items()}

    for mode, results in rows.items():
        for i, ((tag, output), answer) in enumerate(zip(results, answers, strict=True)):
            assert output == answer, (mode, i, output, answer)
            if tag != "stable":
                fields = list(map(int, tag.split(":")))
                if mode == WHOLE:
                    # The original whole-subtree profile omits coordinate
                    # counts. Every visited leaf solves the entire table.
                    box, _, b, _, d, *_ = networks[i]
                    size = len(b)*(len(box)+1) + len(d)*(len(b)+2) + 1
                    jobs = fields[0]*size
                    fields[3:3] = [jobs, jobs]
                    results[i][0] = ":".join(map(str, fields))
                prior = mode.removesuffix(WEIGHTS)
                if mode in COLUMNS:
                    searches = fields.pop()
                    uses = fields.pop()
                    box, _, b, _, d, *_ = networks[i]
                    assert 0 <= searches <= (len(box) + len(b))*fields[0]
                    assert 2*searches <= uses <= max(len(b), len(d))*searches
                    original = list(map(int, rows[prior][i][0].split(":")))
                    assert fields[:4] == original[:4] and fields[5:] == original[5:]
                    assert searches <= fields[4] and fields[4] + uses - searches == original[4]
                    fields[4] = original[4]
                if prior in BIASES:
                    scans = fields.pop()
                    scaled = fields.pop()
                    _, _, b, _, d, *_ = networks[i]
                    assert 0 <= scans <= fields[0] and scans <= scaled <= scans*(len(b)+len(d)+1)
                    original = list(map(int, rows[prior.removesuffix(REUSE)][i][0].split(":")))
                    assert fields[:4] == original[:4] and fields[5:] == original[5:]
                    assert fields[4] + scaled == original[4]
                    fields[4] += scaled
                if ZERO in mode:
                    seed = fields.pop()
                    direct = fields.pop()
                    assert 0 <= seed <= direct and fields[4] + direct <= fields[3]
                    # These fixed schedules ignore profiling counters. Every
                    # direct evaluation replaces exactly one ordinary solve.
                    base = prior.removesuffix(REUSE).removesuffix(ZERO)
                    original = list(map(int, rows[base][i][0].split(":")))
                    assert fields[:4] == original[:4] and fields[5:] == original[5:]
                    assert fields[4] + direct == original[4]
                if EARLY in mode:
                    finished = fields.pop()
                    retired = fields.pop()
                    assert 0 <= finished <= retired
                    assert fields[0] + fields[2] + finished <= fields[1] + 1
                    assert 0 <= fields[4] <= fields[3]
                if mode in CUTS[1:]:
                    assert 0 <= fields.pop() <= fields[1]
                if mode in ORDERS or mode in CUTS or mode in RETIRE or mode in LEAVES or mode in BIASES or mode in COLUMNS:
                    leads = fields.pop()
                    assert 0 <= leads <= fields[1]
                    if "--active-first" in mode:
                        assert leads == fields[1]
                assert len(fields) == (8 if mode == "--adaptive-pruning" or mode in ORDERS else 5)
                if len(fields) == 8:
                    assert 0 <= fields[7] <= fields[6] <= fields[5]
        counts = [list(map(int, tag.split(":"))) for tag, _ in results if tag != "stable"]
        print(mode, "totals", *map(sum, zip(*counts, strict=True)))

    # Different schedules may change work counts. Only the output is invariant.
    changed = sum(q[0] != ":".join(a[0].split(":")[:5]) for q, a in
                  zip(rows["--quadratic"], rows["--adaptive-pruning"], strict=True))
    pairs = sum(len(x.split(",")) for x in answers if x != "none")
    print(f"PASS {len(networks)} networks, {pairs} pairs, {answers.count('none')} unknowns")
    print(f"Adaptive and full quadratic work differed on {changed} networks")

    def solves(row):
        return 0 if row[0] == "stable" else int(row[0].split(":")[4])

    comparisons = [("--adaptive-pruning", o) for o in ORDERS] + [(BASE, cut) for cut in CUTS[1:]]
    comparisons.extend((mode, mode + EARLY) for mode in (WHOLE, BASE))
    comparisons.extend((mode.removesuffix(ZERO), mode) for mode in LEAVES)
    comparisons.extend((mode.removesuffix(REUSE), mode) for mode in BIASES)
    comparisons.extend((mode.removesuffix(WEIGHTS), mode) for mode in COLUMNS)
    for base, order in comparisons:
        delta = [solves(b) - solves(a) for a, b in
                 zip(rows[base], rows[order], strict=True)]
        print(order, "networks with fewer/equal/more exact searches",
              sum(x < 0 for x in delta), delta.count(0), sum(x > 0 for x in delta))


if __name__ == "__main__":
    compare([data for name, data in fixtures() if name.startswith("seed")])
    compare(list(additional_networks()))
    compare(list(wider_networks()))
