"""Compare search work and exact outputs on two seeded network families."""
from concurrent.futures import ThreadPoolExecutor
import random

from check import expected, fixtures, net, request, run


MODES = ("--affine", "--quadratic", "--adaptive-pruning")


def additional_networks():
    """Exercise all four combinations of hidden widths two and three."""
    rng = random.Random(111)

    def vec(size):
        return tuple(rng.randint(-7, 7)/2 for _ in range(size))

    for i in range(96):
        h, k = 2 + i % 2, 2 + (i // 2) % 2
        yield net([(-1, 1), (-0.5, 2)], [vec(2) for _ in range(h)], vec(h),
                  [vec(h) for _ in range(k)], vec(k), vec(k), *vec(2))


def compare(networks):
    requests = [request(data) for data in networks]

    def profile(mode):
        rows = []
        for i in range(0, len(requests), 12):
            rows.extend(run(requests[i:i+12], (mode, "--profile")))
        return [row.split() for row in rows]

    with ThreadPoolExecutor(max_workers=len(MODES)) as pool:
        futures = {mode: pool.submit(profile, mode) for mode in MODES}
        answers = [expected(data)[1] for data in networks]
        rows = {mode: future.result() for mode, future in futures.items()}

    for mode, results in rows.items():
        for i, ((tag, output), answer) in enumerate(zip(results, answers, strict=True)):
            assert output == answer, (mode, i, output, answer)
            if tag != "stable":
                fields = list(map(int, tag.split(":")))
                assert len(fields) == (8 if mode == "--adaptive-pruning" else 5)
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


if __name__ == "__main__":
    compare([data for name, data in fixtures() if name.startswith("seed")])
    compare(list(additional_networks()))
