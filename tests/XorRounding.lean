import XorRounding
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorRoundingChecks
open XorRounding
open XorGrid (stored)
open SigmoidXorStep (L)

theorem neighbors : transition left turn ∧ transition turn right := local_steps

theorem stationary : transition corner corner := fixed_corner

theorem scaled :
    32654634628 * L (stored turn) < 32654634627 * L (stored left) ∧
    32654634628 * L (stored turn) < 32654634629 * L (stored right) :=
  ⟨reversal.1, reversal.2.1⟩

theorem unscaled : L (stored right) < L (stored turn) ∧ L (stored turn) < L (stored left) :=
  reversal.2.2

-- A horizontal threshold allows ties in either direction.
theorem horizontal (y : ℕ → ℝ) (a : ℝ) (init : y 0 = 0)
    (step : ∀ i, (y (i+1) = y i ∧ a ≤ y i) ∨ (y (i+1) = y i+1 ∧ y i ≤ a))
    (n : ℕ) : min ((n:ℝ)+1) a ≤ y (n+1) ∧ y (n+1) ≤ max 0 (a+1) := by
  simpa using switching y a 0 a 0 0 (by norm_num) le_rfl (by simp [init]) n
    (fun i _ => by simpa using step i)

end GeneralizedIntervalArithmetic.XorRoundingChecks

#audit_namespace GeneralizedIntervalArithmetic.XorRoundingChecks
