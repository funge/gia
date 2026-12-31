import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid XorFast

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows2 : Table := eval% (generate (late seed2) 70)

theorem part2 : Linked 11200 (late seed2) 70 := by
  refine ⟨rows2,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
