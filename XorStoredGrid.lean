import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorStoredPeak
open XorGrid XorPeak

-- Only the two exact neighbor gaps need quantitative bounds. Reuse
-- the 16,800 restart and verify ten-update blocks up to step 19,550.
def restart := late XorFast.seed3
private def rows : Table := eval% (generate restart 35)
def box (k : ℕ) := atBlock restart 35 rows k

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

theorem blocks (a : Fin 8) (b : Fin 35) :
    let k := a.val * 35 + b.val
    run (box k) 10 = box (k+1) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorStoredPeak
