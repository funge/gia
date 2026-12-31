import XorPeakBarrier
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorPeakChecks
open SigmoidXorBatch (X Y)
noncomputable section

def value (n : ℕ) := (n:ℝ) * SigmoidBatch.objective .sum X Y
  (SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n)

theorem neighbors : value 19557 < value 19558 ∧ value 19559 < value 19558 :=
  ⟨XorPeak.unique_finite 19557 (by decide) (by decide),
   XorPeak.unique_finite 19559 (by decide) (by decide)⟩

theorem sides : StrictMonoOn value (Set.Iic 19558) ∧ StrictAntiOn value (Set.Icc 19558 100000) :=
  ⟨XorPeak.rising,XorPeak.falling⟩

theorem maximum (i : ℕ) (h : i ≤ 100000) (e : i ≠ 19558) : value i < value 19558 :=
  XorPeak.unique_finite i h e

theorem extension (tail : ∀ n : ℕ, 100000 ≤ n → value (n+1) < value n) :
    StrictAntiOn value (Set.Ici 19558) ∧ ∀ n : ℕ, n ≠ 19558 → value n < value 19558 :=
  (XorPeak.global_of_afterReplay tail).2

end
end GeneralizedIntervalArithmetic.XorPeakChecks

#audit_namespace GeneralizedIntervalArithmetic.XorPeakChecks
