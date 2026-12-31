import XorScaledDescent
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorScaledDescentChecks
open SigmoidXorBatch (X Y)
open Real (log)
open Filter Topology
noncomputable section

-- State the result using the original training rule and unshifted index.
def loss (n : ℕ) :=
  SigmoidBatch.objective .sum X Y
    (SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n)

def value (n : ℕ) := (n:ℝ)*loss n

theorem initial_rise : value 0 < value 1 := by
  simp only [value,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul]
  exact XorDescent.positive (SigmoidIteration.model 1)

theorem consecutive :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*loss (n+1) < (n:ℝ)*loss n := by
  filter_upwards [XorScaledDescent.eventually_decreasing] with n hn
  rw [← Nat.cast_add_one]
  exact hn

-- Every later scaled loss is strictly smaller and still above the limit.
theorem tail : ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → i < j → 33/2 < value j ∧ value j < value i := by
  obtain ⟨a,ha⟩ := XorScaledDescent.strict_tail
  obtain ⟨b,hb⟩ := eventually_atTop.mp XorCorrection.above
  refine ⟨max a b,?_⟩
  intro i j hi hij
  obtain ⟨ai,bi⟩ := max_le_iff.mp hi
  exact ⟨hb j (bi.trans hij.le),ha ai (ai.trans hij.le) hij⟩

-- Reverse the sign convention to check the forward difference itself.
theorem forward :
    Tendsto (fun n : ℕ => (log n)^5 / log (log n) *
      ((n:ℝ)*(value (n+1)-value n))) atTop (𝓝 (-36832/81)) := by
  have h := XorScaledDescent.decrement.neg
  rw [← neg_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change -(_ * ((n:ℝ)*(value n-value (n+1)))) = _
  ring

end
end GeneralizedIntervalArithmetic.XorScaledDescentChecks

#audit_namespace GeneralizedIntervalArithmetic.XorScaledDescentChecks
