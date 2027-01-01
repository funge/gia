import XorTail
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorTailChecks
open XorTail SigmoidXorBatch
noncomputable section

def value (n : ℕ) := (n:ℝ) * SigmoidBatch.objective .sum X Y
  (SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n)

-- No input about step sizes, signs of changes or future states.
theorem invariant (p : Frame) (r : p.Region) :
    p.next.Region ∧ p.next.S < p.S := ⟨r.step.2,r.step.1⟩

theorem decreasing (i : ℕ) (entry : (state i).Region) :
    StrictAntiOn value (Set.Ici i) := by
  intro n hn m _ lt
  change i ≤ n at hn
  induction m,lt using Nat.le_induction with
  | base => exact (from_entry entry n hn).2
  | succ m h ih => exact lt_trans (from_entry entry m (hn.trans (Nat.le_of_succ_le h))).2 (ih (hn.trans (Nat.le_of_succ_le h)))

theorem zero_logit_change : theta 0 = 1/2 := by simp [theta]

end
end GeneralizedIntervalArithmetic.XorTailChecks

#audit_namespace GeneralizedIntervalArithmetic.XorTailChecks
