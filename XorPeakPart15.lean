import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid XorFast

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows15 : Table := eval% (generate (late seed15) 70)

theorem part15 : Linked 84000 (late seed15) 70 := by
  refine ⟨rows15,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
