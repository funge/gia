import ReluBackprop

namespace GeneralizedIntervalArithmetic.ReluBatch
open ReluBackprop

noncomputable section
variable {n h k : ℕ}

/-- All examples share the same parameter vector. Repeated examples count separately. -/
def sumLoss (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h) : ℝ :=
  ∑ a, loss (X a) (t a) p

def sumGradient (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h) : Params n h :=
  ∑ a, gradient p (X a) (t a)

def meanLoss [NeZero k] (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h) : ℝ :=
  (k : ℝ)⁻¹ * sumLoss X t p

def meanGradient [NeZero k] (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h) :
    Params n h :=
  (k : ℝ)⁻¹ • sumGradient X t p

/-- Symmetry lets us reuse linearity in the perturbation for the coefficients. -/
private theorem swap (g d : Params n h) : pairing g d = pairing d g := by
  simp [pairing, mul_comm]

theorem sum_deriv (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h)
    (hd : ∀ a, HasFDerivAt (loss (X a) (t a)) (pairing (gradient p (X a) (t a))) p) :
    HasFDerivAt (sumLoss X t) (pairing (sumGradient X t p)) p := by
  convert HasFDerivAt.sum (u := Finset.univ) (fun a _ => hd a) using 1
  apply ContinuousLinearMap.ext
  intro d
  rw [swap, sumGradient, map_sum, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => swap _ _)

theorem mean_deriv [NeZero k] (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h)
    (hd : HasFDerivAt (sumLoss X t) (pairing (sumGradient X t p)) p) :
    HasFDerivAt (meanLoss X t) (pairing (meanGradient X t p)) p := by
  convert hd.const_mul (k : ℝ)⁻¹ using 1
  apply ContinuousLinearMap.ext
  intro d
  rw [swap, meanGradient, map_smul, swap d]
  rfl

theorem hasFDerivAt_sumLoss (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (p : Params n h)
    (hne : ∀ a j, preactivation p (X a) j ≠ 0) :
    HasFDerivAt (sumLoss X t) (pairing (sumGradient X t p)) p :=
  sum_deriv X t p fun a => hasFDerivAt_loss p (X a) (t a) (hne a)

theorem hasFDerivAt_meanLoss [NeZero k] (X : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (p : Params n h) (hne : ∀ a j, preactivation p (X a) j ≠ 0) :
    HasFDerivAt (meanLoss X t) (pairing (meanGradient X t p)) p :=
  mean_deriv X t p (hasFDerivAt_sumLoss X t p hne)

end
end GeneralizedIntervalArithmetic.ReluBatch
