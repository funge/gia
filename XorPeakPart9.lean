import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid XorFast

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows9 : Table := eval% (generate (late seed9) 70)

theorem part9 : Linked 50400 (late seed9) 70 := by
  refine ⟨rows9,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
