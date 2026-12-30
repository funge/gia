import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows8 : Table := eval% (generate seed7 70)

theorem part8 : Linked seed7 seed8 70 := by
  refine ⟨rows8,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorFast
