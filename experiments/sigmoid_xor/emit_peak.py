"""Turn check_peak --propose output into XorBridgePart*.lean in a new directory."""

import argparse
from pathlib import Path
import sys


PART_SIZE = 112
SCALE = 2**64
AXES = 6


def slab(index, line):
    values = [round(float(x) * SCALE) for x in line.split()]
    if len(values) != 3 + 4 * AXES:
        raise ValueError(f"expected 27 values on line {index + 1}")
    # When v²/√n gets very small, rounding adjacent radii independently
    # can lose containment by a few grid units. Give its radius eight
    # extra units per link in this range. Lean checks both the enlarged
    # slab and its overlap with its successor.
    values[3 + 2 * AXES + 5] += 8 * max(0, index - 700)
    fields = list(map(str, values))
    vectors = ["![" + ",".join(fields[i:i + AXES]) + "]"
               for i in range(3, len(fields), AXES)]
    return "⟨" + ",".join(fields[:3]) + ",\n   " + ",\n   ".join(vectors) + "⟩"


def names(prefix, count, width, indent):
    rows = [",".join(f"{prefix}{i}" for i in range(start, min(start + width, count)))
            for start in range(0, count, width)]
    return (",\n" + " " * indent).join(rows)


def render(part, rows):
    namespace = f"GeneralizedIntervalArithmetic.XorBridge.Part{part}"
    result = f"""import XorBridgeGrid

-- Dyadic slab proposals checked against the discrete update in Lean.
namespace {namespace}
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

"""
    for i, row in enumerate(rows):
        result += f"""private def s{i} : Slab :=
  {row}
private theorem ok{i} : s{i}.valid = true := by decide +kernel

"""
    return result + f"""def slabs : List Slab := [
  {names('s', len(rows), 12, 2)}]

theorem checked : slabs.all Slab.valid = true := by
  simp only [slabs,List.all_cons,List.all_nil,Bool.true_and,
    {names('ok', len(rows), 10, 4)}]

end {namespace}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    rows = [slab(i, line) for i, line in enumerate(sys.stdin)]
    if len(rows) != 2344:
        parser.error(f"expected 2344 slabs, got {len(rows)}")
    args.directory.mkdir()
    for part, start in enumerate(range(0, len(rows), PART_SIZE)):
        path = args.directory / f"XorBridgePart{part}.lean"
        path.write_text(render(part, rows[start:start + PART_SIZE]), encoding="utf-8")


if __name__ == "__main__":
    main()
