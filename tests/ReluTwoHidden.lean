import ReluTwoHidden
import AuditPolicy
import Mathlib.Data.Fin.VecNotation

namespace GeneralizedIntervalArithmetic.ReluTwoHiddenChecks
open ReluTwoHidden
open ReluNetworkInference (relu)

noncomputable def x : Fin 2 → ℝ := ![2, -3]

/-- Distinct widths expose a swapped index. Each layer has both signs. -/
noncomputable def p : Params 2 3 4 :=
  ((![![1, 1], ![0, 1], ![2, -1]], ![3, 1, -4]),
   ![![1, 7, 2], ![-2, 1, 1], ![3, -4, -1], ![0, 2, -1]],
   ![-3, 3, -4, 1], ![-2, 3, 5, -1], 1)

noncomputable def expected : Params 2 3 4 :=
  ((![![80, -120], ![0, 0], ![10, -15]], ![40, 0, 5]),
   ![![20, 0, 30], ![-30, 0, -45], ![0, 0, 0], ![0, 0, 0]],
   ![10, -15, 0, 0], ![-25, -10, 0, 0], -5)

theorem first : firstPreactivation p x = ![2, -2, 3] := by
  funext j
  fin_cases j <;> norm_num [firstPreactivation, LinearModelInference.predict, IntervalDotProduct.dot,
    Fin.sum_univ_succ, p, x]

theorem activated : firstActivation p x = ![2, 0, 3] := by
  funext j
  rw [firstActivation, first]
  fin_cases j <;> norm_num [relu]

theorem second : secondPreactivation p x = ![5, 2, -1, -2] := by
  funext l
  simp only [secondPreactivation, ReluBackprop.preactivation, activated]
  fin_cases l <;> norm_num [LinearModelInference.predict, IntervalDotProduct.dot,
    Fin.sum_univ_succ, relu, p]

theorem forward : predict p x = -3 := by
  change LinearModelInference.predict _ _ (fun l => relu (secondPreactivation p x l)) = _
  rw [second]
  norm_num [LinearModelInference.predict, IntervalDotProduct.dot, Fin.sum_univ_succ, relu, p]

/-- Two downstream paths add to 40, cancel partially to 5, and supply a
nonzero signal of 55 that the inactive first-layer neuron must suppress. -/
theorem upstream : ReluBackprop.inputGradient p.2 (firstActivation p x) 2 = ![40, 55, 5] := by
  funext j
  change (∑ l, (predict p x - 2) * p.2.2.2.1 l *
    ReluBackprop.mask (secondPreactivation p x l) * p.2.1 l j) = _
  rw [forward, second]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, p, ReluBackprop.mask]

theorem masked : firstDelta p x 2 = ![40, 0, 5] := by
  funext j
  rw [firstDelta, upstream, first]
  fin_cases j <;> norm_num [ReluBackprop.mask]

theorem blocks : gradient p x 2 = expected := by
  simp only [gradient, masked]
  have hp : ReluBackprop.predict p.2 (firstActivation p x) = -3 := forward
  have hz : ReluBackprop.preactivation p.2 (firstActivation p x) = ![5, 2, -1, -2] := second
  simp only [ReluBackprop.gradient, hp, hz, firstActivation, first]
  ext j i <;> try fin_cases j
  all_goals try fin_cases i
  all_goals norm_num [expected, x, p, ReluBackprop.mask, relu]

theorem derivative : HasFDerivAt (loss x 2) (pairing expected) p := by
  rw [← blocks]
  apply hasFDerivAt_loss
  · intro j
    rw [first]
    fin_cases j <;> norm_num
  · intro l
    rw [second]
    fin_cases l <;> norm_num

/-- Check each nonzero coefficient against a simultaneous perturbation. -/
theorem action (d : Params 2 3 4) :
    fderiv ℝ (loss x 2) p d =
      80 * d.1.1 0 0 - 120 * d.1.1 0 1 + 10 * d.1.1 2 0 - 15 * d.1.1 2 1 +
      40 * d.1.2 0 + 5 * d.1.2 2 +
      20 * d.2.1 0 0 + 30 * d.2.1 0 2 - 30 * d.2.1 1 0 - 45 * d.2.1 1 2 +
      10 * d.2.2.1 0 - 15 * d.2.2.1 1 -
      25 * d.2.2.2.1 0 - 10 * d.2.2.2.1 1 - 5 * d.2.2.2.2 := by
  rw [derivative.fderiv]
  simp [pairing, ReluBackprop.pairing, expected, Fin.sum_univ_succ]
  ring

/-- With no second-layer neurons only the output bias contributes. -/
theorem empty_second {n h : ℕ} (q d : Params n h 0) (u : Fin n → ℝ) (t : ℝ)
    (hne : ∀ j, firstPreactivation q u j ≠ 0) :
    fderiv ℝ (loss u t) q d = (q.2.2.2.2 - t) * d.2.2.2.2 := by
  rw [(hasFDerivAt_loss q u t hne (fun l => Fin.elim0 l)).fderiv]
  simp [pairing, gradient, firstDelta, ReluBackprop.pairing, ReluBackprop.inputGradient,
    ReluBackprop.gradient, ReluBackprop.predict, LinearModelInference.predict,
    IntervalDotProduct.dot]

end GeneralizedIntervalArithmetic.ReluTwoHiddenChecks
#audit_namespace GeneralizedIntervalArithmetic.ReluTwoHiddenChecks
