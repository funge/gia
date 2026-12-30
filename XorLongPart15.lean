import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows15 : Table := eval% (generate seed14 70)

theorem part15 : Linked seed14 seed15 70 := by
  refine ⟨rows15,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorFast
