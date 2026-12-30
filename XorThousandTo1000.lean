import XorThousandBlock

namespace GeneralizedIntervalArithmetic.XorThousand

-- Lake can check this hundred independently. Each kernel reduction
-- covers five steps to bound the memory used by its reduction cache.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 80000000 in
theorem through1000 (j : Fin 20) : block (180+j.val) = true := by
  fin_cases j <;> decide +kernel

end GeneralizedIntervalArithmetic.XorThousand
