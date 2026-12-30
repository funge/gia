import SigmoidXorTrajectory

namespace GeneralizedIntervalArithmetic.XorThousandReal
open SigmoidXorTrajectory

def degree := 32
def bits := 160

-- Separate declarations keep the numerals within the kernel stack.
-- The replay checks every proposed box, including across these boundaries.
private def continueFrom (d : Data) := generate degree bits 100 (state bits d 100)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def d1 : Data := eval% (generate degree bits 100)
private def d2 : Data := eval% (continueFrom d1)
private def d3 : Data := eval% (continueFrom d2)
private def d4 : Data := eval% (continueFrom d3)
private def d5 : Data := eval% (continueFrom d4)
private def d6 : Data := eval% (continueFrom d5)
private def d7 : Data := eval% (continueFrom d6)
private def d8 : Data := eval% (continueFrom d7)
private def d9 : Data := eval% (continueFrom d8)
private def d10 : Data := eval% (continueFrom d9)

def data : Data :=
  let parts := [d1,d2,d3,d4,d5,d6,d7,d8,d9]
  (parts.flatMap Prod.fst ++ d10.1,parts.flatMap (fun d => d.2.take 100) ++ d10.2)

def row := SigmoidXorTrajectory.row data
def box := state bits data

end GeneralizedIntervalArithmetic.XorThousandReal
