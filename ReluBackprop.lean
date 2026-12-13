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

/-- Transpose the hidden weight matrix against the hidden bias gradients.
This is the error signal to pass back to the preceding layer. -/
def inputGradient (p : Params n h) (x : Fin n → ℝ) (target : ℝ) (i : Fin n) : ℝ :=
  ∑ j, (gradient p x target).2.1 j * p.1 j i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem relu_deriv {f : E → ℝ} {D : E →L[ℝ] ℝ} {p : E}
    (hf : HasFDerivAt f D p) (hne : f p ≠ 0) :
    HasFDerivAt (fun q => relu (f q)) (mask (f p) • D) p := by
  have hc := hf.continuousAt
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [mask, if_neg (not_lt_of_ge hn.le), zero_smul]
    apply (hasFDerivAt_const (0 : ℝ) p (𝕜 := ℝ)).congr_of_eventuallyEq
    exact (hc.eventually_lt continuousAt_const hn).mono fun _ hq => max_eq_left hq.le
  · rw [mask, if_pos hp, one_smul]
    apply hf.congr_of_eventuallyEq
    exact (continuousAt_const.eventually_lt hc hp).mono fun _ hq => max_eq_right hq.le

private theorem half_square_deriv {f : E → ℝ} {p : E}
    {D : E →L[ℝ] ℝ} (hf : HasFDerivAt f D p) :
    HasFDerivAt (fun q => (1 / 2 : ℝ) * f q ^ 2) (f p • D) p := by
  simp only [sq]
  convert (hf.mul hf).const_mul (1 / 2 : ℝ) using 1
  apply ContinuousLinearMap.ext
  intro d
  simp
  ring

private theorem pullback (e : ℝ) (v m a db dv : Fin h → ℝ)
    (W dW : Fin h → Fin n → ℝ) (x dx : Fin n → ℝ) (dc : ℝ) :
    (∑ j, ((∑ i, e * v j * m j * x i * dW j i) + e * v j * m j * db j +
      e * a j * dv j)) + e * dc + (∑ i, (∑ j, e * v j * m j * W j i) * dx i) =
    e * ((∑ j, (v j * (m j * ((∑ i, (W j i * dx i + x i * dW j i)) + db j)) +
      a j * dv j)) + dc) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := Fin h)),
    add_right_comm, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  abel

private theorem coord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → Fin n → F} {D : E →L[ℝ] (Fin n → F)} {p : E}
    (hf : HasFDerivAt f D p) (i : Fin n) :
    HasFDerivAt (fun q => f q i)
      ((ContinuousLinearMap.proj (φ := fun _ : Fin n => F) i).comp D) p :=
  (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => F) i (f p)).comp p hf

/-- Chain rule for a trainable network whose input may also vary. Both
contributions use the same perturbation of the underlying parameter space. -/
theorem hasFDerivAt_loss_comp {P : E → Params n h} {dP : E →L[ℝ] Params n h}
    {X : E → Fin n → ℝ} {dX : Fin n → E →L[ℝ] ℝ} {p : E} (target : ℝ)
    (hp : HasFDerivAt P dP p) (hx : ∀ i, HasFDerivAt (fun q => X q i) (dX i) p)
    (hne : ∀ j, preactivation (P p) (X p) j ≠ 0) :
    HasFDerivAt (fun q => loss (X q) target (P q))
      ((pairing (gradient (P p) (X p) target)).comp dP +
        ∑ i, inputGradient (P p) (X p) target i • dX i) p := by
  have terms := HasFDerivAt.sum (u := Finset.univ) (fun (j : Fin h) _ =>
    let hw := coord hp.fst j
    let dot := HasFDerivAt.sum (u := Finset.univ) (fun (i : Fin n) _ =>
      (coord hw i).mul (hx i))
    let affine := dot.add (coord hp.snd.fst j)
    (coord hp.snd.snd.fst j).mul (relu_deriv affine (hne j)))
  have pred := terms.add hp.snd.snd.snd
  convert half_square_deriv (pred.sub_const target) using 1
  apply ContinuousLinearMap.ext
  intro d
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact pullback (predict (P p) (X p) - target) (P p).2.2.1
    (fun j => mask (preactivation (P p) (X p) j))
    (fun j => relu (preactivation (P p) (X p) j)) (dP d).2.1 (dP d).2.2.1
    (P p).1 (dP d).1 (X p) (fun i => dX i d) (dP d).2.2.2

/-- Total Fréchet derivative for one example away from all ReLU kinks.
The input and target stay fixed while all weights and biases may vary together. -/
theorem hasFDerivAt_loss (p : Params n h) (x : Fin n → ℝ) (target : ℝ)
    (hne : ∀ j, preactivation p x j ≠ 0) :
    HasFDerivAt (loss x target) (pairing (gradient p x target)) p := by
  simpa using hasFDerivAt_loss_comp (X := fun _ => x) (dX := fun _ => 0) target
    (hasFDerivAt_id (𝕜 := ℝ) p) (fun i => hasFDerivAt_const (x i) p) hne

end
end GeneralizedIntervalArithmetic.ReluBackprop
