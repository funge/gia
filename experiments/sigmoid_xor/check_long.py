"""Cross-check the long trajectory with an uninterrupted Decimal iteration."""

from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import ROOT, aggregate, check_losses, check_updates, parameters


def segment(folder, index):
    path = Path(folder) / f"part-{index}"
    with path.open("w") as output:
        subprocess.run(["lake", "env", "lean", "--run", "experiments/sigmoid_xor/Main.lean",
                        "train", "100000", str(index)], stdout=output, cwd=ROOT, check=True)
    return path


def inputs(folder):
    # Only the Lean proposals use segments. The independent models run
    # sequentially and never restart from a proposed checkpoint.
    with ThreadPoolExecutor(max_workers=4) as pool:
        for path in pool.map(lambda j: segment(folder, j), range(18)):
            with path.open() as lines:
                yield from lines
            path.unlink()


def grid(row, reference):
    tag, bits, *pairs = row.split()
    assert (tag, bits) == ("grid", "576")
    widths = []
    for pair, value in zip(pairs, reference, strict=True):
        lo, hi = map(int, pair.split(":"))
        assert lo <= Fraction(value) * 2**576 <= hi, (pair, value)
        widths.append((hi-lo) / 2**576)
    return widths[0], max(widths[1:])


def check(lines):
    shifts = [(0, 0)]*4
    exact, stored = parameters("decimal"), parameters("binary64")
    a, *g = aggregate(exact, shifts, 1)
    b, *h = aggregate(stored, shifts, 1)
    initial = (a, b)
    worst = (abs(a-b), 0)
    ties = []
    for step in range(1, 100001):
        assert next(lines).split() == ["step", str(step), "5", "144"]
        stored = check_updates([next(lines) for _ in range(7)], stored, h, step, ties)
        exact = [x-y/2 for x, y in zip(exact, g, strict=True)]
        old_a, old_b = a, b
        a, *g = aggregate(exact, shifts, 1)
        b, *h = aggregate(stored, shifts, 1)
        check_losses(next(lines), "decimal", old_a, a)
        check_losses(next(lines), "binary64", old_b, b)
        widths = grid(next(lines), [a, *exact])
        worst = max(worst, (abs(a-b), step))
        if step % 10000 == 0:
            print(f"{step}  {a:.21f}  {b:.21f}  width {widths[0]:.7e}", flush=True)
    for label, old, new in zip(("decimal", "binary64"), initial, (a, b), strict=True):
        check_losses(next(lines), label, old, new)
        assert D("0.993553") < (old-new)/old < D("0.993554")
    assert next(lines, None) is None
    assert worst[0] < D("5e-17")
    assert D("9e-18") < b-a < D("10e-18")
    assert widths[0] < 1e-32
    assert ties == [(77, 5), (380, 6), (1450, 4), (2836, 0), (2836, 1)]
    print(f"Largest observed loss gap {worst[0]:.9e} at step {worst[1]}")
    print(f"Final maximum parameter width {widths[1]:.9e}")
    diff = max(abs(x-y) for x, y in zip(exact, stored, strict=True))
    print(f"Final maximum parameter difference {diff:.9e}")
    print("Passed 700,000 updates, both trajectories and cumulative losses.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory, localcontext() as context:
        context.prec = 200
        check(inputs(directory))
