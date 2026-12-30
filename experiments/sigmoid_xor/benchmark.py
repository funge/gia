"""Measure Lean kernel replay on the first thirty paired XOR updates."""

from pathlib import Path
import resource
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]

PREAMBLE = """import XorLongGrid
open GeneralizedIntervalArithmetic XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 200000000

-- Same checker and precisions as the 10,000-step experiment. Change
-- only how the state is carried from one check to the next.
def carry (s t : State) : ℕ → Bool
  | 0 => decide (s = t)
  | n+1 => check s && carry (next s) t n

-- Build all proposals for all cases to keep the common costs comparable.
def snapshots : List Snapshot := eval% ((XorFast.generate XorFast.init 1).flatten)
def seed (i : ℕ) := decode (snapshots.getD i (encode XorFast.init))
"""

CASES = {
    "imports and proposals": None,
    "prefix replay (352, 128)": "block i",
    "carry state (352, 128)": "carry (checkpoint i) (checkpoint (i+1)) 10",
    "long replay (576, 144)": "XorFast.replay (seed i) (seed (i+1)) 10",
}


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def benchmark(folder):
    for name, expression in CASES.items():
        source = PREAMBLE
        if expression:
            source += f"""
example (j : Fin 3) : let i := j.val; {expression} = true := by
  fin_cases j <;> decide +kernel
"""
        file = Path(folder) / "Replay.lean"
        file.write_text(source)
        start = time.monotonic()
        before = cpu()
        subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, check=True)
        print(f"{name:<28} {cpu()-before:6.2f} CPU s {time.monotonic()-start:6.2f} elapsed s",
              flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        benchmark(folder)
