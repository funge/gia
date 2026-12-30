import XorLongSeeds

namespace GeneralizedIntervalArithmetic.XorFast
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def rows2 : Table := eval% (generate seed1 70)

theorem part2 : Linked seed1 seed2 70 := by
  refine ⟨rows2,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorFast
