import XorPeakGrid

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid

set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

private def block7 : Table := eval% (generate (early 560) 10)

theorem prefix7 : Linked 5600 (early 560) 10 := by
  refine ⟨block7,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block8 : Table := eval% (generate (early 640) 10)

theorem prefix8 : Linked 6400 (early 640) 10 := by
  refine ⟨block8,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block9 : Table := eval% (generate (early 720) 10)

theorem prefix9 : Linked 7200 (early 720) 10 := by
  refine ⟨block9,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block10 : Table := eval% (generate (early 800) 10)

theorem prefix10 : Linked 8000 (early 800) 10 := by
  refine ⟨block10,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block11 : Table := eval% (generate (early 880) 10)

theorem prefix11 : Linked 8800 (early 880) 10 := by
  refine ⟨block11,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block12 : Table := eval% (generate (early 960) 5)

theorem prefix12 : Linked 9600 (early 960) 5 := by
  refine ⟨block12,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private def block13 : Table := eval% (generate (early 1000) 15)

theorem prefix13 : Linked 10000 (early 1000) 15 := by
  refine ⟨block13,?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end GeneralizedIntervalArithmetic.XorPeak
