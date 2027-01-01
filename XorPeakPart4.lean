import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid XorFast

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows4 : Table := eval% (generate (late seed4) 70)

theorem part4 : Linked 22400 (late seed4) 70 := by
  refine ⟨rows4,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
