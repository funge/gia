import ReluNetworkInference
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace GeneralizedIntervalArithmetic.ReluBackprop
open ReluNetworkInference (relu)

noncomputable section

/-- Hidden weights (rows), hidden biases, output weights and output bias. -/
abbrev Params (n h : ℕ) :=
  (Fin h → Fin n → ℝ) × (Fin h → ℝ) × (Fin h → ℝ) × ℝ

variable {n h : ℕ}

def preactivation (p : Params n h) (x : Fin n → ℝ) (j : Fin h) : ℝ :=
  LinearModelInference.predict (p.1 j) (p.2.1 j) x

def predict (p : Params n h) (x : Fin n → ℝ) : ℝ :=
  LinearModelInference.predict p.2.2.1 p.2.2.2 (fun j => relu (preactivation p x j))

/-- The real parameter extension agrees with the fixed network on rational data. -/
theorem predict_of_rat (W : Fin h → Fin n → ℚ) (b v : Fin h → ℚ) (c : ℚ)
    (x : Fin n → ℝ) :
    predict ((fun j i => W j i), (fun j => b j), (fun j => v j), c) x =
      ReluNetworkInference.predict W b v c x := rfl

def loss (x : Fin n → ℝ) (target : ℝ) (p : Params n h) : ℝ :=
  (1 / 2 : ℝ) * (predict p x - target) ^ 2

/-- Used as a derivative only at nonzero exact preactivations. -/
def mask (z : ℝ) : ℝ := if 0 < z then 1 else 0

def gradient (p : Params n h) (x : Fin n → ℝ) (target : ℝ) : Params n h :=
  let e := predict p x - target
  let db := fun j => e * p.2.2.1 j * mask (preactivation p x j)
  (fun j i => db j * x i, db, fun j => e * relu (preactivation p x j), e)

/-- Pair all four coefficient blocks with an arbitrary joint perturbation. -/
def pairing (g : Params n h) : Params n h →L[ℝ] ℝ where
  toFun d := (∑ j, ((∑ i, g.1 j i * d.1 j i) + g.2.1 j * d.2.1 j +
    g.2.2.1 j * d.2.2.1 j)) + g.2.2.2 * d.2.2.2
  map_add' := by
    intros
    simp [mul_add, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intros
    simp [mul_add, Finset.mul_sum, mul_left_comm]
  cont := by fun_prop

/-- With the example fixed, each hidden affine form is linear in the parameters. -/
private def row (x : Fin n → ℝ) (j : Fin h) : Params n h →L[ℝ] ℝ where
  toFun p := preactivation p x j
  map_add' := by
    intros
    simp [preactivation, LinearModelInference.predict, IntervalDotProduct.dot,
      add_mul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intros
    simp [preactivation, LinearModelInference.predict, IntervalDotProduct.dot,
      mul_add, Finset.mul_sum, mul_assoc]
  cont := by
    unfold preactivation LinearModelInference.predict IntervalDotProduct.dot
    fun_prop

private theorem activation_deriv (p : Params n h) (x : Fin n → ℝ) (j : Fin h)
    (hne : preactivation p x j ≠ 0) :
    HasFDerivAt (fun q => relu (preactivation q x j))
      (mask (preactivation p x j) • row x j) p := by
  have hc : ContinuousAt (fun q => preactivation q x j) p := (row x j).continuous.continuousAt
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [mask, if_neg (not_lt_of_ge hn.le), zero_smul]
    apply (hasFDerivAt_const (0 : ℝ) p (𝕜 := ℝ)).congr_of_eventuallyEq
    exact (hc.eventually_lt continuousAt_const hn).mono fun _ hq => max_eq_left hq.le
  · rw [mask, if_pos hp, one_smul]
    apply (row x j).hasFDerivAt.congr_of_eventuallyEq
    exact (continuousAt_const.eventually_lt hc hp).mono fun _ hq => max_eq_right hq.le

private theorem half_square_deriv {f : Params n h → ℝ} {p : Params n h}
    {D : Params n h →L[ℝ] ℝ} (hf : HasFDerivAt f D p) :
    HasFDerivAt (fun q => (1 / 2 : ℝ) * f q ^ 2) (f p • D) p := by
  simp only [sq]
  convert (hf.mul hf).const_mul (1 / 2 : ℝ) using 1
  apply ContinuousLinearMap.ext
  intro d
  simp
  ring

private theorem row_pairing (e v m a db dv : ℝ) (x dw : Fin n → ℝ) :
    (∑ i, e * v * m * x i * dw i) + e * v * m * db + e * a * dv =
      e * (v * (m * ((∑ i, dw i * x i) + db)) + a * dv) := by
  simp only [mul_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Total Fréchet derivative for one example away from all ReLU kinks.
The input and target stay fixed while all weights and biases may vary together. -/
theorem hasFDerivAt_loss (p : Params n h) (x : Fin n → ℝ) (target : ℝ)
    (hne : ∀ j, preactivation p x j ≠ 0) :
    HasFDerivAt (loss x target) (pairing (gradient p x target)) p := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  have hv := hid.snd.snd.fst
  have terms := HasFDerivAt.sum (u := Finset.univ) (fun (j : Fin h) _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin h => ℝ) j p.2.2.1).comp p hv).mul
      (activation_deriv p x j (hne j)))
  have pred := terms.add hid.snd.snd.snd
  convert half_square_deriv (pred.sub_const target) using 1
  apply ContinuousLinearMap.ext
  intro d
  simp [pairing, gradient, row, ContinuousLinearMap.sum_apply, Function.comp_def,
    predict, preactivation, LinearModelInference.predict, IntervalDotProduct.dot]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact row_pairing _ _ _ _ _ _ x (d.1 j)

end
end GeneralizedIntervalArithmetic.ReluBackprop
