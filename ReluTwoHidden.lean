import ReluBackprop

namespace GeneralizedIntervalArithmetic.ReluTwoHidden
open ReluNetworkInference (relu)
open ReluBackprop (mask inputGradient)

noncomputable section

/-- First-layer weights and biases followed by the existing one-hidden-layer model. -/
abbrev Params (n h k : ℕ) :=
  ((Fin h → Fin n → ℝ) × (Fin h → ℝ)) × ReluBackprop.Params h k

variable {n h k : ℕ}

def firstPreactivation (p : Params n h k) (x : Fin n → ℝ) (j : Fin h) : ℝ :=
  LinearModelInference.predict (p.1.1 j) (p.1.2 j) x

def firstActivation (p : Params n h k) (x : Fin n → ℝ) (j : Fin h) : ℝ :=
  relu (firstPreactivation p x j)

def secondPreactivation (p : Params n h k) (x : Fin n → ℝ) : Fin k → ℝ :=
  ReluBackprop.preactivation p.2 (firstActivation p x)

def predict (p : Params n h k) (x : Fin n → ℝ) : ℝ :=
  ReluBackprop.predict p.2 (firstActivation p x)

def loss (x : Fin n → ℝ) (target : ℝ) (p : Params n h k) : ℝ :=
  ReluBackprop.loss (firstActivation p x) target p.2

/-- Sum contributions from the second layer before applying the first mask. -/
def firstDelta (p : Params n h k) (x : Fin n → ℝ) (target : ℝ) (j : Fin h) : ℝ :=
  inputGradient p.2 (firstActivation p x) target j * mask (firstPreactivation p x j)

theorem firstDelta_eq (p : Params n h k) (x : Fin n → ℝ) (target : ℝ) (j : Fin h) :
    firstDelta p x target j =
      (∑ l, (predict p x - target) * p.2.2.2.1 l * mask (secondPreactivation p x l) * p.2.1 l j) *
        mask (firstPreactivation p x j) := rfl

def gradient (p : Params n h k) (x : Fin n → ℝ) (target : ℝ) : Params n h k :=
  let db := firstDelta p x target
  ((fun j i => db j * x i, db), ReluBackprop.gradient p.2 (firstActivation p x) target)

/-- Action of the six gradient blocks on a simultaneous parameter perturbation. -/
def pairing (g : Params n h k) : Params n h k →L[ℝ] ℝ where
  toFun d := ReluBackprop.pairing g.2 d.2 +
    ∑ j, ((∑ i, g.1.1 j i * d.1.1 j i) + g.1.2 j * d.1.2 j)
  map_add' := by
    intros
    simp [mul_add, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intros
    simp [mul_add, Finset.mul_sum, mul_left_comm]
  cont := by fun_prop

private def row (x : Fin n → ℝ) (j : Fin h) : Params n h k →L[ℝ] ℝ where
  toFun p := firstPreactivation p x j
  map_add' := by
    intros
    simp [firstPreactivation, LinearModelInference.predict, IntervalDotProduct.dot,
      add_mul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intros
    simp [firstPreactivation, LinearModelInference.predict, IntervalDotProduct.dot,
      mul_add, Finset.mul_sum, mul_assoc]
  cont := by
    unfold firstPreactivation LinearModelInference.predict IntervalDotProduct.dot
    fun_prop

/-- Total derivative of half the squared error, for arbitrary finite widths
and nonzero exact preactivations in both hidden layers. -/
theorem hasFDerivAt_loss (p : Params n h k) (x : Fin n → ℝ) (target : ℝ)
    (h₁ : ∀ j, firstPreactivation p x j ≠ 0) (h₂ : ∀ l, secondPreactivation p x l ≠ 0) :
    HasFDerivAt (loss x target) (pairing (gradient p x target)) p := by
  have hx (j : Fin h) : HasFDerivAt (fun q => firstActivation q x j)
      (mask (firstPreactivation p x j) • row x j) p :=
    ReluBackprop.relu_deriv (row x j).hasFDerivAt (h₁ j)
  convert ReluBackprop.hasFDerivAt_loss_comp (X := fun q => firstActivation q x) target
    (hasFDerivAt_id (𝕜 := ℝ) p).snd hx h₂ using 1
  apply ContinuousLinearMap.ext
  intro d
  simp [pairing, gradient, firstDelta, row, firstPreactivation, ContinuousLinearMap.sum_apply,
    LinearModelInference.predict, IntervalDotProduct.dot, Finset.mul_sum, mul_add,
    mul_assoc, mul_left_comm, mul_comm]

end
end GeneralizedIntervalArithmetic.ReluTwoHidden
