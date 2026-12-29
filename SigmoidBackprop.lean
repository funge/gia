import LogisticModelInference
import ReluBackprop
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace GeneralizedIntervalArithmetic.SigmoidBackprop
open LogisticModelInference (sigmoid)
open IntervalDotProduct (dot)
open ReluBackprop (coord)

variable {n h : ℕ}

/-- Direct input-to-output weights followed by hidden rows, hidden
biases, readout weights and the output bias. All are trainable. -/
abbrev Params (α : Type) (n h : ℕ) :=
  (Fin n → α) × (Fin h → Fin n → α) × (Fin h → α) × (Fin h → α) × α

noncomputable def map {α β : Type} (f : α → β) (p : Params α n h) : Params β n h :=
  (fun i => f (p.1 i), fun j i => f (p.2.1 j i), fun j => f (p.2.2.1 j),
    fun j => f (p.2.2.2.1 j), f p.2.2.2.2)

noncomputable section

def hidden (p : Params ℝ n h) (x : Fin n → ℝ) (j : Fin h) :=
  sigmoid (ReluBackprop.preactivation p.2 x j)

def logit (p : Params ℝ n h) (x : Fin n → ℝ) :=
  dot p.1 x + (dot p.2.2.2.1 (hidden p x) + p.2.2.2.2)

def predict (p : Params ℝ n h) (x : Fin n → ℝ) := sigmoid (logit p x)

def loss (x : Fin n → ℝ) (target : ℝ) (p : Params ℝ n h) :=
  (1 / 2 : ℝ) * (predict p x - target) ^ 2

/-- The argument is the activation, so both passes can use the
same sigmoid value. -/
def slope (a : ℝ) := a * (1 - a)

theorem sigmoid_deriv (z : ℝ) : HasDerivAt sigmoid (slope (sigmoid z)) z := by
  have h := Real.hasDerivAt_exp z
  have hp := Real.exp_pos z
  convert h.div (h.const_add 1) (by dsimp; positivity) using 1
  simp only [sigmoid,slope]
  field_simp
  ring

def gradient (p : Params ℝ n h) (x : Fin n → ℝ) (target : ℝ) : Params ℝ n h :=
  let a := hidden p x
  let y := predict p x
  let δ := (y - target) * slope y
  let d := fun j => δ * p.2.2.2.1 j * slope (a j)
  (fun i => δ * x i, fun j i => d j * x i, d, fun j => δ * a j, δ)

def pairing (g : Params ℝ n h) : Params ℝ n h →L[ℝ] ℝ where
  toFun d := dot g.1 d.1 + ReluBackprop.pairing g.2 d.2
  map_add' := by intros; simp [dot,mul_add,Finset.sum_add_distrib]; abel
  map_smul' := by intros; simp [dot,mul_add,Finset.mul_sum,mul_left_comm]
  cont := by unfold dot; fun_prop

/-- Total derivative of half the squared error with respect to all
parameters simultaneously. Inputs and target are fixed. -/
theorem hasFDerivAt_loss (p : Params ℝ n h) (x : Fin n → ℝ) (target : ℝ) :
    HasFDerivAt (loss x target) (pairing (gradient p x target)) p := by
  have hp := hasFDerivAt_id (𝕜 := ℝ) p
  have direct := HasFDerivAt.sum (u := Finset.univ) (fun (i : Fin n) _ =>
    (coord hp.fst i).mul_const (x i))
  have terms := HasFDerivAt.sum (u := Finset.univ) (fun (j : Fin h) _ =>
    let hw := coord hp.snd.fst j
    let row := HasFDerivAt.sum (u := Finset.univ) (fun (i : Fin n) _ =>
      (coord hw i).mul_const (x i))
    let z := row.add (coord hp.snd.snd.fst j)
    (coord hp.snd.snd.snd.fst j).mul
      ((sigmoid_deriv _).comp_hasFDerivAt p z))
  have out := direct.add (terms.add hp.snd.snd.snd.snd)
  have y := (sigmoid_deriv _).comp_hasFDerivAt p out
  convert ReluBackprop.half_square_deriv (y.sub_const target) using 1
  apply ContinuousLinearMap.ext
  intro d
  simp [pairing,gradient,ReluBackprop.pairing,dot,mul_add,Finset.mul_sum,mul_assoc]
  rfl

end
end GeneralizedIntervalArithmetic.SigmoidBackprop
