"""Turn rounding --blocks output into a standalone Lean certificate client."""

import sys
from typing import NamedTuple


class Row(NamedTuple):
    index: int
    count: int
    start: tuple[int, ...]
    end: tuple[int, ...]
    ticks: tuple[int, ...] | None


# Separate windows are deliberately not linked across unchecked gaps.
WINDOWS = {
    100000: (100002, "XorFast.seed18.2", "second"),
    383935: (383936, "lowSide", "highSide"),
    32654624628: (32654644628, "early", "later"),
    7999000000000: (8000000000000, "late", "eightTrillion"),
}


def rows(lines):
    for line in lines:
        fields = line.split()
        if not fields or fields[0] not in ("block", "boundary"):
            continue
        index, count, *data = map(int, fields[1:])
        if index < 0 or count <= 0 or len(data) != 10 or not all(0 <= x < 2**64 for x in data):
            raise ValueError(f"invalid block at {index}")
        start, end = tuple(data[:5]), tuple(data[5:])
        if fields[0] == "boundary":
            if count != 1:
                raise ValueError("expected a single step at the binade boundary")
            ticks = None
        else:
            delta = [y-x for x, y in zip(start, end, strict=True)]
            if any(d <= 0 or d % count for d in delta):
                raise ValueError(f"invalid displacement at {index}")
            ticks = tuple(d//count for d in delta)
        yield Row(index, count, start, end, ticks)


def coalesce(records):
    """Merge identical proposals. Only Lean decides if the larger block works."""
    groups = []
    for r in records:
        if groups:
            prev = groups[-1][-1]
            stop = prev.index + prev.count
            if r.index < stop or (r.index == stop and prev.end != r.start):
                raise ValueError(f"overlap or broken word link at {r.index}")
            if r.index == stop:
                if r.ticks and r.ticks == prev.ticks:
                    groups[-1][-1] = prev._replace(count=prev.count+r.count, end=r.end)
                else:
                    groups[-1].append(r)
                continue
        groups.append([r])
    return groups


def vector(values):
    return "⟨" + ",".join(map(str, values)) + "⟩"


def chunk(r):
    if r.count == 1:
        return ".single " + vector(r.end)
    return f".block ⟨{r.count},{vector(r.ticks)}⟩"


def render(groups):
    windows = [(g[0].index, g[-1].index+g[-1].count) for g in groups]
    if windows != [(i, data[0]) for i, data in WINDOWS.items()]:
        raise ValueError(f"unexpected replay windows {windows}")
    result = """import XorBlockReplay
namespace GeneralizedIntervalArithmetic.XorBlocks.Exported
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

"""
    for group in groups:
        n = group[0].index
        stop, left, right = WINDOWS[n]
        chunks = ",\n    ".join(map(chunk, group))
        result += f"""theorem window{n} :
    {left} = ({vector(group[0].start)} : Point) ∧
    {right} = ({vector(group[-1].end)} : Point) ∧
    verify [{chunks}] {left} {stop-n} {right} = true := by
  decide +kernel

"""
    return result + "end GeneralizedIntervalArithmetic.XorBlocks.Exported\n"


if __name__ == "__main__":
    print(render(coalesce(rows(sys.stdin))), end="")
