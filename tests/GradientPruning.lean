import GradientPruning
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientPruningChecks
open GradientPruning GradientInterior GradientBox HardwareAddition
open GradientOptimal (scale)

def result (rs : List Region) :=
  (search rs).map fun s => (s.best.lo,s.best.hi,s.skipped,s.tested,s.solved)

#guard (result [[],[]]).isNone
#guard result [[(3,-2)]] == some (-6,-6,1,0,0)

-- Vertices alone would miss both signs of the interior extremum.
#guard result [[(-1,-1),(1,1)]] == some (0,1,0,1,1)
#guard result [[(-1,1),(1,-1)]] == some (-1,0,0,1,1)
#guard result [[(1,-5),(2,-2)]] == some (-16/3,-4,0,1,1)

-- Both initial vertex products are zero. The first solve finds 1/4
-- and makes the *whole* next region redundant, including equality.
#guard result [[(1,0),(0,1)],[(1/2,0),(0,1/2)]] == some (0,1/4,1,1,1)
#guard result [[(1/2,0),(0,1/2)],[(1,0),(0,1)]] == some (0,1/4,0,2,2)

-- A witness from another region can also remove a segment alone.
-- The rectangle reaches 1, the middle coefficient is 1/2 and the
-- actual maximum is 1/4. A witness below 1/4 cannot justify a skip.
#guard result [[(1,0),(0,1)],[(1,1/2)]] == some (0,1/2,1,1,0)
#guard result [[(1,0),(0,1)],[(1,1/8)]] == some (0,1/4,1,1,1)
#guard result [[(1,0),(0,1)],[(1,1)]] == some (0,1,2,0,0)

-- A one-sided minimum at an excluded, non-binary64 activation boundary.
#guard (evaluate (n := 1) (h := 1) (k := 1)
  ⟨fun _ _ => 3*scale,fun _ => -scale,fun _ _ => scale,fun _ => 0,fun _ => scale,scale⟩
  (fun _ => ⟨0,scale⟩)).any fun bs =>
    bs.head?.any fun b => b.lo == 0x3fd5555555555555 && b.hi == 0x4008000000000000

-- An infeasible strict domain cannot initialize the witness pair.
theorem empty (rs : List Region) (h : rs.flatten = []) : search rs = none := by
  simp [search,h]

end GeneralizedIntervalArithmetic.GradientPruningChecks

#audit_namespace GeneralizedIntervalArithmetic.GradientPruningChecks
