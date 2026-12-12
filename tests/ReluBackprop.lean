import ReluBackprop
import AuditPolicy
import Mathlib.Data.Fin.VecNotation

namespace GeneralizedIntervalArithmetic.ReluBackpropChecks
open ReluBackprop

noncomputable def x : Fin 2 → ℝ := ![2, -3]
noncomputable def p : Params 2 2 := (![![1, 1], ![0, 1]], ![3, 1], ![-2, 5], 1)
noncomputable def expected : Params 2 2 := (![![20, -30], ![0, 0]], ![10, 0], ![-10, 0], -5)

theorem hidden : preactivation p x = ![2, -2] := by
  funext j
  fin_cases j <;> norm_num [preactivation, LinearModelInference.predict,
    IntervalDotProduct.dot, Fin.sum_univ_succ, p, x]

theorem forward : predict p x = -3 := by
  simp only [predict, hidden]
  norm_num [LinearModelInference.predict, IntervalDotProduct.dot,
    Fin.sum_univ_succ, ReluNetworkInference.relu, p]

theorem blocks : gradient p x 2 = expected := by
  simp only [gradient, forward, hidden]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j i
    fin_cases j <;> fin_cases i <;> norm_num [expected, p, x, mask]
  · funext j
    fin_cases j <;> norm_num [expected, p, mask]
  · funext j
    fin_cases j <;> norm_num [expected, ReluNetworkInference.relu]
  · norm_num [expected]

theorem derivative : HasFDerivAt (loss x 2) (pairing expected) p := by
  rw [← blocks]
  apply hasFDerivAt_loss
  intro j
  rw [hidden]
  fin_cases j <;> norm_num

/-- Check the coefficient positions against an arbitrary perturbation. -/
theorem action (d : Params 2 2) :
    fderiv ℝ (loss x 2) p d =
      20 * d.1 0 0 - 30 * d.1 0 1 + 10 * d.2.1 0 - 10 * d.2.2.1 0 - 5 * d.2.2.2 := by
  rw [derivative.fderiv]
  simp [pairing, expected, Fin.sum_univ_succ]
  ring

end GeneralizedIntervalArithmetic.ReluBackpropChecks
#audit_namespace GeneralizedIntervalArithmetic.ReluBackpropChecks
