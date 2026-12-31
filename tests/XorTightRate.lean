import XorTightRate
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorTightRateChecks
open XorTightRate
open SigmoidXorBatch (X Y)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open Filter Asymptotics

-- No additional hypotheses on the weights or activation margins.
theorem historical :
    (fun n => SigmoidBatch.objective .sum X Y (SigmoidIteration.iterate
      (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n)) =Θ[atTop]
        (fun n : ℕ => 1/(n:ℝ)) := loss_theta

-- Both certificates use the same shift, including at the endpoint.
theorem sandwich (n : ℕ) (hn : 100000 ≤ n) :
    0 < 4*coefficient ∧ 4*coefficient / ((n:ℝ)+190000) ≤ L (model n) ∧
      L (model n) ≤ 50 / ((n:ℝ)+190000) :=
  ⟨mul_pos (by norm_num) coefficient_pos,loss_lower n hn,XorRate.loss_bound n hn⟩

theorem endpoint : 4*coefficient / 290000 ≤ L (model 100000) := by
  have h := loss_lower 100000 le_rfl
  norm_num at h ⊢
  exact h

theorem labels (i : Fin 4) :
    (fun n => |SigmoidBackprop.predict (model n) (X i) - ![(0:ℝ),1,1,0] i|) =Θ[atTop]
      (fun n : ℕ => 1 / Real.sqrt (n:ℝ)) := by
  have eq : Y i = ![(0:ℝ),1,1,0] i := by
    fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  rw [← eq]
  exact prediction_theta i

end GeneralizedIntervalArithmetic.XorTightRateChecks

#audit_namespace GeneralizedIntervalArithmetic.XorTightRateChecks
