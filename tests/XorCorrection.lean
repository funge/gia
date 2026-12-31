import XorCorrection
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorCorrectionChecks
open SigmoidXorBatch (X Y)
open Real (log)
open Filter Topology
noncomputable section

-- Fix the original initialization, objective, learning rate and step index.
def run (n : ℕ) :=
  SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n

def loss (n : ℕ) := SigmoidBatch.objective .sum X Y (run n)

theorem historical :
    Tendsto (fun n : ℕ => log n ^ 4 / log (log n) * ((n:ℝ)*loss n-16.5))
      atTop (𝓝 (9208/81)) := by
  rw [show (16.5:ℝ) = 33/2 by norm_num]
  exact XorCorrection.next_order

theorem each (i : Fin 4) :
    Tendsto (fun n : ℕ => log n ^ 2 * ((n:ℝ)*SigmoidBackprop.loss (X i) (Y i) (run n)
      - ![(2:ℝ),9/2,9/2,11/2] i)) atTop (𝓝 (![20/9,-4/9,-4/9,(-4:ℝ)/3] i)) :=
  XorCorrection.row i

-- Combining the row corrections, including both mixed inputs, gives zero.
theorem cancel : Tendsto (fun n : ℕ => log n ^ 2 * ((n:ℝ)*loss n-33/2))
    atTop (𝓝 0) := by
  have h := (((each 0).add (each 1)).add (each 2)).add (each 3)
  let row := fun i => ![20/9,-4/9,-4/9,(-4:ℝ)/3] i
  have e : row 0+row 1+row 2+row 3 = 0 := by
    change (20:ℝ)/9 + -4/9 + -4/9 + -4/3 = 0
    norm_num
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (log n)^2*((n:ℝ)*SigmoidBackprop.loss (X 0) (Y 0) (run n)-2) +
      (log n)^2*((n:ℝ)*SigmoidBackprop.loss (X 1) (Y 1) (run n)-9/2) +
      (log n)^2*((n:ℝ)*SigmoidBackprop.loss (X 2) (Y 2) (run n)-9/2) +
      (log n)^2*((n:ℝ)*SigmoidBackprop.loss (X 3) (Y 3) (run n)-11/2) = _
  simp [loss,SigmoidBatch.objective,SigmoidBatch.factor,Fin.sum_univ_succ]
  ring

theorem sign : ∀ᶠ n : ℕ in atTop, 33/2 < (n:ℝ)*loss n := XorCorrection.above

end
end GeneralizedIntervalArithmetic.XorCorrectionChecks

#audit_namespace GeneralizedIntervalArithmetic.XorCorrectionChecks
