import XorThousandTrace
import XorThousandBoxes

namespace GeneralizedIntervalArithmetic.XorThousand
open SigmoidXorTraining

/-- Block k checks updates 5k+1 through 5k+5. Both initial states are
determined by the preceding proposals. Soundness requires all blocks. -/
def block (k : ℕ) : Bool :=
  let real := (List.range 5).all fun j =>
    SigmoidXorTrajectory.link XorThousandReal.degree XorThousandReal.bits
      XorThousandReal.data (5*k+j)
  let binary := replay (XorThousandBinary.state (5*k))
    ((XorThousandBinary.records.drop (5*k)).take 5)
  real && binary

end GeneralizedIntervalArithmetic.XorThousand
