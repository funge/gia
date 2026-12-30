import XorGridBlocks

namespace GeneralizedIntervalArithmetic.XorGrid

set_option maxRecDepth 64000 in
set_option maxHeartbeats 250000000 in
theorem through5000 (j : Fin 50) : block (450+j.val) = true := by
  fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorGrid
