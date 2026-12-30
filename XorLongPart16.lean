import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows16 : Table := eval% (generate seed15 70)

theorem part16 : Linked seed15 seed16 70 := by
  refine ⟨rows16,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorFast
