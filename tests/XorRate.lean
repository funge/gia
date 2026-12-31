import XorRate
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorRateChecks
open XorRate
open SigmoidIteration (model)
open SigmoidXorStep (L)
open SigmoidXorBatch (X Y)

-- Check the bound on the original objective and printed initialization.
theorem historical (n : ℕ) (hn : 100000 ≤ n) :
    SigmoidBatch.objective .sum X Y
      (SigmoidIteration.iterate (1/2) .sum X Y
        (SigmoidGradient.real SigmoidXor.parameters) n) ≤ 50 / ((n:ℝ)+190000) :=
  loss_bound n hn

-- Test the prefix clamp, the exact boundary and a nonintegral quotient.
theorem budgets :
    lossSteps 1 = 100000 ∧ lossSteps (1/5800) = 100000 ∧
    lossSteps (3/100000) = 1476667 ∧ lossSteps (1/10000) = 310000 ∧
    lossSteps (1/1000000) = 49810000 ∧ predictionSteps (1/100) = 810000 ∧
    predictionSteps (1/1000) = 99810000 ∧ predictionSteps (1/10000) = 9999810000 := by
  decide +kernel

theorem rounded_up :
    ¬ (50:ℝ) / (1476666 + 190000) ≤ 3/100000 ∧
      L (model 1476667) ≤ 3/100000 := by
  constructor
  · norm_num
  · have h := loss_after (ε := 3/100000) (by norm_num) (n := 1476667) (by decide +kernel)
    norm_num at h
    exact h

theorem millionth (n : ℕ) (hn : 49810000 ≤ n) : L (model n) ≤ 1/1000000 := by
  have h := loss_after (ε := 1/1000000) (by norm_num)
    (le_trans (by decide +kernel : lossSteps (1/1000000) ≤ 49810000) hn)
  norm_num at h
  exact h

theorem all_rows (n : ℕ) (hn : 99810000 ≤ n) (i : Fin 4) :
    |SigmoidBackprop.predict (model n) (X i) - Y i| ≤ 1/1000 := by
  have h := prediction_after (ε := 1/1000) (by norm_num)
    (le_trans (by decide +kernel : predictionSteps (1/1000) ≤ 99810000) hn) i
  norm_num at h
  exact h

end GeneralizedIntervalArithmetic.XorRateChecks

#audit_namespace GeneralizedIntervalArithmetic.XorRateChecks
