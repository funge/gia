"""Compare kernel checks of identical stored XOR trajectories in fresh Lean processes."""

from pathlib import Path
import resource
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
CASES = (("rapid", 512), ("middle", 128), ("mixed", 128), ("prefix", 128))

PREAMBLE = """import XorShortRuns
open GeneralizedIntervalArithmetic XorShort
set_option maxRecDepth 64000
set_option maxHeartbeats 200000000
"""


def source(name, count, adaptive):
    # Both paths generate the same sample words using the stored update rule.
    # Only proposals are evaluated outside the kernel. Check the complete
    # chain again in a new theorem, from the same input to the same output.
    p = f"{name}Start"
    if adaptive and name in ("rapid", "middle"):
        return PREAMBLE + f"""def pieces : List Piece := eval% (generate {p} {count})
#eval (pieces.length, (pieces.filter fun c => c.count == 1).length)
example : verify pieces {p} {count} {name}End = true := by decide +kernel
"""
    # Keep long chains of fallback checks in 16-update pages on both sides.
    page_count = count // 16
    planner = "pages" if adaptive else "singlePages"
    return PREAMBLE + f"""def singlePages (first : XorBlocks.Point) (width count : ℕ) :
    List (XorBlocks.Point × List Piece) := Id.run do
  let mut q := first
  let mut acc := []
  for _ in List.range count do
    let qs := samples q width
    acc := (q,singles qs) :: acc
    q := qs.getLast?.getD q
  return acc.reverse
def data : List (XorBlocks.Point × List Piece) := eval% ({planner} {p} 16 {page_count})
#eval let xs := data.flatMap Prod.snd; (xs.length, (xs.filter fun c => c.count == 1).length)
example : Linked {p} {name}End 16 {page_count} := by
  refine ⟨data,by decide +kernel,?_⟩
  intro i
  fin_cases i <;> decide +kernel
"""


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def measure(path, label, script):
    path.write_text(script)
    start = time.monotonic()
    before = cpu()
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE)
    output = result.stdout
    if result.returncode:
        raise RuntimeError(output)
    elapsed = time.monotonic() - start
    print(f"{label:<24} {cpu()-before:7.2f} CPU s  {elapsed:7.2f} elapsed s  {output.strip()}",
          flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        file = Path(folder) / "Benchmark.lean"
        print("Adaptive results include (pieces, singles). Times include imports and generation.")
        measure(file, "imports", PREAMBLE)
        for name, n in CASES:
            for adaptive in (True, False):
                label = "adaptive" if adaptive else "single"
                measure(file, f"{name} {n} {label}", source(name, n, adaptive))
