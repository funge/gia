import ReluBatch
import AuditPolicy
import Mathlib.Data.Fin.VecNotation

namespace GeneralizedIntervalArithmetic.ReluBatchChecks
open ReluBatch ReluBackprop

noncomputable def p : Params 2 2 := (![![1, 1], ![0, 1]], ![3, 1], ![-2, 5], 1)
noncomputable def X : Fin 2 → Fin 2 → ℝ := ![![2, -3], ![-6, 1]]
noncomputable def t : Fin 2 → ℝ := ![2, 8]

/-- The two examples activate opposite rows. Their errors are -5 and 3. -/
theorem hidden (a : Fin 2) : preactivation p (X a) = ![![2, -2], ![-2, 2]] a := by
  funext j
  fin_cases a <;> fin_cases j <;> norm_num [preactivation, LinearModelInference.predict,
    IntervalDotProduct.dot, Fin.sum_univ_succ, p, X]

theorem output (a : Fin 2) : predict p (X a) = ![-3, 11] a := by
  rw [predict, hidden]
  fin_cases a <;> norm_num [LinearModelInference.predict, IntervalDotProduct.dot,
    Fin.sum_univ_succ, ReluNetworkInference.relu, p]

theorem smooth (a j : Fin 2) : preactivation p (X a) j ≠ 0 := by
  rw [hidden]
  fin_cases a <;> fin_cases j <;> norm_num

noncomputable def total : Params 2 2 := (![![20, -30], ![-90, 15]], ![10, 15], ![-10, 6], -2)
noncomputable def average : Params 2 2 := (![![10, -15], ![-45, 15/2]], ![5, 15/2], ![-5, 3], -1)

theorem losses : sumLoss X t p = 17 ∧ meanLoss X t p = 17 / 2 := by
  norm_num [meanLoss, sumLoss, Fin.sum_univ_two, loss, output, t]

theorem blocks : sumGradient X t p = total := by
  simp only [sumGradient, Fin.sum_univ_two, gradient, output, hidden]
  ext j i <;> try fin_cases j
  all_goals try fin_cases i
  all_goals norm_num [total, X, t, p, mask, ReluNetworkInference.relu]

theorem sum_action : HasFDerivAt (sumLoss X t) (pairing total) p := by
  rw [← blocks]
  exact hasFDerivAt_sumLoss X t p smooth

theorem mean_action : HasFDerivAt (meanLoss X t) (pairing average) p := by
  have h := hasFDerivAt_meanLoss X t p smooth
  have he : meanGradient X t p = average := by
    rw [meanGradient, blocks]
    ext j i <;> try fin_cases j
    all_goals try fin_cases i
    all_goals norm_num [average, total]
  rwa [he] at h

theorem empty {n h : ℕ} (q : Params n h) :
    HasFDerivAt (sumLoss (k := 0) Fin.elim0 Fin.elim0) (pairing 0) q := by
  simpa [sumGradient] using hasFDerivAt_sumLoss (k := 0) Fin.elim0 Fin.elim0 q
    (fun a => Fin.elim0 a)

end GeneralizedIntervalArithmetic.ReluBatchChecks
#audit_namespace GeneralizedIntervalArithmetic.ReluBatchChecks
