import XorLimit
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorLimitChecks
open SigmoidXorBatch (X Y)
open SigmoidIteration (model)
open Filter Topology

-- Use the original training definition and n itself, with no time shift.
theorem historical :
    Tendsto (fun n : ℕ => (n:ℝ) * SigmoidBatch.objective .sum X Y
      (SigmoidIteration.iterate (1/2) .sum X Y
        (SigmoidGradient.real SigmoidXor.parameters) n)) atTop (𝓝 16.5) := by
  rw [show (16.5:ℝ) = 33/2 by norm_num]
  exact XorLimit.scaled_loss

-- Check the factor of 1/2 and both occurrences of the positive label.
theorem squared_errors (i : Fin 4) :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (SigmoidBackprop.predict (model n) (X i) - ![(0:ℝ),1,1,0] i)^2)
      atTop (𝓝 (![(4:ℝ),9,9,11] i)) := by
  have label : Y i = ![(0:ℝ),1,1,0] i := by
    fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  have coeff : 2*XorLimit.share i = ![(4:ℝ),9,9,11] i := by
    fin_cases i <;> norm_num [XorLimit.share]
  have h := (XorLimit.row i).const_mul 2
  rw [coeff] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [SigmoidBackprop.loss,label]
  ring

-- A mean over four rows on this same trajectory scales by 1/4.
theorem mean_on_sum_trajectory :
    Tendsto (fun n : ℕ => (n:ℝ)*SigmoidBatch.objective .mean X Y (model n))
      atTop (𝓝 (33/8)) := by
  have h := XorLimit.scaled_loss.div_const 4
  rw [show (33:ℝ)/2/4 = 33/8 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  norm_num [SigmoidXorStep.L,SigmoidBatch.objective,SigmoidBatch.factor]
  ring

end GeneralizedIntervalArithmetic.XorLimitChecks

#audit_namespace GeneralizedIntervalArithmetic.XorLimitChecks
