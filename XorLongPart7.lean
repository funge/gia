import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows7 : Table := eval% (generate seed6 70)

theorem part7 : Linked seed6 seed7 70 := by
  refine ⟨rows7,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorFast
