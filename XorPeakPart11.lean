import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid XorFast

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows11 : Table := eval% (generate (late seed11) 70)

theorem part11 : Linked 61600 (late seed11) 70 := by
  refine ⟨rows11,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
