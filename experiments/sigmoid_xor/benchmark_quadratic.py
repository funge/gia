"""Recheck the same stored endpoints with first- and second-order bounds."""

from pathlib import Path
from tempfile import TemporaryDirectory

import benchmark_short as first

PREAMBLE = "import XorQuadraticPlan\n" + first.PREAMBLE


def source(name, count):
    p = f"{name}Start"
    sizes = "[16,14,12,10,8,6]" if name == "prefix" else "[128,64,32,16,8]"
    pages = count // 128
    return PREAMBLE + f"""
namespace GeneralizedIntervalArithmetic.XorQuadratic
def data : List (XorBlocks.Point × List Piece) := eval% (pages {p} 128 {pages} {sizes})
#eval let xs := data.flatMap Prod.snd; (xs.length, (xs.filter fun c => c.count == 1).length)
example : Linked {p} {name}End 128 {pages} := by
  refine ⟨data,by decide +kernel,?_⟩
  intro i
  fin_cases i
  all_goals decide +kernel
end GeneralizedIntervalArithmetic.XorQuadratic
"""


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        file = Path(folder) / "Benchmark.lean"
        print("Both columns include imports, generation and kernel checking. Counts are (pieces, singles).")
        first.measure(file, "imports", PREAMBLE)
        for name, count in reversed(first.CASES):
            base = "import XorQuadraticPlan\n" + first.source(name, count, True)
            first.measure(file, f"{name} {count} linear", base)
            first.measure(file, f"{name} {count} quadratic", source(name, count))
