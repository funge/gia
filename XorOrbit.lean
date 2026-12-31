import XorRate

namespace GeneralizedIntervalArithmetic.XorOrbit
open LogisticModelInference (sigmoid sigmoid_range)
open SigmoidBackprop (predict gradient)
open SigmoidXorBatch (X Y)
open SigmoidXorStep (L)
open SigmoidIteration (model)
open Real (exp exp_pos)
noncomputable section

-- Use positive signs for the negatives of the two shared weights and
-- readout. Symmetry will be proved from the full update, not assumed.
structure State where
  v : ℝ
  c : ℝ
  d : ℝ
  b : ℝ
  w : ℝ

namespace State
variable (p : State)
noncomputable def point : XorDescent.Point :=
  (Function.const _ (-p.d), Function.const _ (Function.const _ (-p.w)),
    Function.const _ p.b, Function.const _ (-p.v), p.c)

def a := sigmoid p.b
def f := sigmoid (p.b - p.w)
def g := sigmoid (p.b - 2*p.w)
def x := p.v*p.a - p.c
def y := p.c - p.d - p.v*p.f
def z := 2*p.d - p.c + p.v*p.g

def H := p.v*p.a*(1-p.a)
def I := p.v*p.f*(1-p.f)
def J := p.v*p.g*(1-p.g)
end State

def err (x : ℝ) := sigmoid (-x)
def mass (x : ℝ) := (err x)^2*(1-err x)/2

theorem err_formula (x : ℝ) : err x = 1/(1+exp x) := by
  rw [err,sigmoid,Real.exp_neg]
  have := exp_pos x
  field_simp
  ring

theorem flip (x : ℝ) : sigmoid x = 1 - err x := by
  rw [err_formula,sigmoid]
  have := exp_pos x
  field_simp

namespace State
variable (p : State)
def A := mass p.x
def B := mass p.y
def C := mass p.z
def dv := p.a*p.A - 2*p.f*p.B + p.g*p.C
def dc := -p.A + 2*p.B - p.C
def dd := p.C - p.B
def db := p.H*p.A - 2*p.I*p.B + p.J*p.C
def dw := p.I*p.B - p.J*p.C

def next : State := ⟨p.v+p.dv,p.c+p.dc,p.d+p.dd,p.b+p.db,p.w+p.dw⟩

theorem row (i : Fin 4) :
    SigmoidBackprop.hidden p.point (X i) 0 = ![p.a,p.f,p.f,p.g] i ∧
    predict p.point (X i) = ![err p.x,1-err p.y,1-err p.y,err p.z] i := by
  have ha : SigmoidBackprop.hidden p.point (X i) 0 = ![p.a,p.f,p.f,p.g] i := by
    fin_cases i <;> simp [SigmoidBackprop.hidden,ReluBackprop.preactivation,
      LinearModelInference.predict,point,X,SigmoidXorBatch.bits,IntervalDotProduct.dot,
      Fin.sum_univ_two,a,f,g] <;> congr 1 <;> ring
  refine ⟨ha,?_⟩
  simp only [predict,SigmoidBackprop.logit,IntervalDotProduct.dot,Fin.sum_univ_two,
    Fin.sum_univ_one,ha]
  fin_cases i <;> simp [point,X,SigmoidXorBatch.bits,← flip] <;>
    simp only [err,x,y,z] <;> congr 1 <;> ring

theorem batch : L p.point = (err p.x ^ 2 + 2*err p.y ^ 2 + err p.z ^ 2)/2 := by
  norm_num [L,SigmoidBatch.objective,SigmoidBatch.factor,SigmoidBackprop.loss,
    Fin.sum_univ_succ,(p.row _).2,Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  ring

set_option maxHeartbeats 2000000 in
theorem update : p.next.point = SigmoidStep.step (1/2) .sum X Y p.point := by
  have h (i : Fin 4) := (p.row i).2
  simp only [SigmoidStep.step,SigmoidBatch.grad,SigmoidBatch.factor,Rat.cast_one,one_smul,
    Fin.sum_univ_succ,gradient,h]
  ext i j <;> simp [next,point,dv,dc,dd,db,dw,H,I,J,A,B,C,mass,SigmoidBackprop.slope,
    X,Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target] <;>
    try fin_cases i
  all_goals try fin_cases j
  all_goals simp [SigmoidBackprop.hidden,ReluBackprop.preactivation,LinearModelInference.predict,
    IntervalDotProduct.dot,Fin.sum_univ_two,a,f,g,sub_eq_add_neg,two_mul,add_comm,add_left_comm,add_assoc]
  all_goals ring
end State

def orbit : ℕ → State
  | 0 => ⟨94/10,63/10,42/10,22/10,64/10⟩
  | n+1 => (orbit n).next

theorem exact_run (n : ℕ) : (orbit n).point = model n := by
  induction n with
  | zero =>
    have par : SigmoidXor.parameters =
        ((fun _ => -42/10),(fun _ _ => -64/10),(fun _ => 22/10),(fun _ => -94/10),63/10) := rfl
    ext i j <;> norm_num [orbit,State.point,model,SigmoidIteration.iterate,SigmoidXorBatch.θ,
      SigmoidGradient.real,SigmoidBackprop.map,par]
  | succ n ih =>
    rw [orbit,State.update,ih]
    unfold model
    rw [SigmoidIteration.iterate]
