import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def block0 : Table := eval% (generate (early 0) 10)

theorem prefix0 : Linked 0 (early 0) 10 := by
  refine ⟨block0,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block1 : Table := eval% (generate (early 80) 10)

theorem prefix1 : Linked 800 (early 80) 10 := by
  refine ⟨block1,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block2 : Table := eval% (generate (early 160) 10)

theorem prefix2 : Linked 1600 (early 160) 10 := by
  refine ⟨block2,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block3 : Table := eval% (generate (early 240) 10)

theorem prefix3 : Linked 2400 (early 240) 10 := by
  refine ⟨block3,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block4 : Table := eval% (generate (early 320) 10)

theorem prefix4 : Linked 3200 (early 320) 10 := by
  refine ⟨block4,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block5 : Table := eval% (generate (early 400) 10)

theorem prefix5 : Linked 4000 (early 400) 10 := by
  refine ⟨block5,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block6 : Table := eval% (generate (early 480) 10)

theorem prefix6 : Linked 4800 (early 480) 10 := by
  refine ⟨block6,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
