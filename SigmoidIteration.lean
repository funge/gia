import SigmoidXorStep

namespace GeneralizedIntervalArithmetic.SigmoidIteration
open SigmoidStep SigmoidBackprop SigmoidBatch
open SigmoidGradient (Contains)

variable {n h k : ℕ}

/-- Iterate the exact update, with one fixed training set and no
rounding of the mathematical parameters between steps. -/
noncomputable def iterate (η : ℝ) (r : Reduction k) (x : Fin k → Fin n → ℝ)
    (y : Fin k → ℝ) (p : Params ℝ n h) : ℕ → Params ℝ n h
  | 0 => p
  | m+1 => step η r x y (iterate η r x y p m)

/-- Materialize the whole state between steps. Storing functions here
would let a coordinate query re-evaluate earlier gradient computations. -/
structure Box (n h : ℕ) where
  direct : Vector QInterval n
  weights : Vector (Vector QInterval n) h
  biases : Vector QInterval h
  readout : Vector QInterval h
  offset : QInterval

def store (P : Params QInterval n h) : Box n h :=
  ⟨Vector.ofFn P.1,Vector.ofFn (fun j => Vector.ofFn (P.2.1 j)),Vector.ofFn P.2.2.1,
    Vector.ofFn P.2.2.2.1,P.2.2.2.2⟩

@[inline]
def Box.view (B : Box n h) : Params QInterval n h :=
  (fun i => B.direct[i],fun j i => B.weights[j][i],fun j => B.biases[j],
    fun j => B.readout[j],B.offset)

private theorem get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn i.isLt

theorem view_store (P : Params QInterval n h) : (store P).view = P := by
  simp only [store,Box.view,get]

def enclose (degree bits : ℕ) (η : ℚ) (r : Reduction k) (X : Fin k → Fin n → QInterval)
    (t : Fin k → ℚ) (P : Params QInterval n h) : ℕ → Box n h
  | 0 => store P
  | m+1 => store (boxStep degree bits η r (enclose degree bits η r X t P m).view X t)

theorem enclose_sound (degree bits : ℕ) (η : ℚ) (r : Reduction k)
    {X : Fin k → Fin n → QInterval} {x : Fin k → Fin n → ℝ}
    (hx : ∀ i, IntervalDotProduct.InBox (X i) (x i)) (t : Fin k → ℚ)
    {P : Params QInterval n h} {p : Params ℝ n h} (hp : Contains P p) (m : ℕ) :
    Contains (enclose degree bits η r X t P m).view (iterate η r x (fun i => t i) p m) := by
  induction m with
  | zero => simpa only [enclose,view_store] using hp
  | succ m ih =>
    rw [enclose,view_store]
    exact boxStep_sound degree bits η r ih hx t

open SigmoidXorBatch SigmoidXorStep

noncomputable def model := iterate (1/2) .sum X Y θ

def box (m : ℕ) := enclose 19 88 (1/2) .sum inputs targets
  (SigmoidGradient.singleton SigmoidXor.parameters) m

theorem model_enclosed (m : ℕ) : Contains (box m).view (model m) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    enclose_sound 19 88 (1/2) .sum SigmoidXorBatch.inBox targets
      (SigmoidGradient.singleton_sound SigmoidXor.parameters) m

def objectiveBounds (m : ℕ) := evaluate 19 88 .sum (box m).view inputs targets

theorem loss_enclosed (m : ℕ) : (objectiveBounds m).Contains (L (model m)) :=
  evaluate_sound 19 88 .sum (model_enclosed m) SigmoidXorBatch.inBox targets

/-- The eleventh pair compares the initial model with the final one. -/
private def generate : List LossWords :=
  let losses := (List.range 11).map objectiveBounds
  let get := fun i => losses.getD i (.point 0)
  (List.range 10).map (fun i => proposals (get i) (get (i+1))) ++
    [proposals (get 0) (get 10)]

def certificates : List LossWords := eval% generate

def words (i : ℕ) : LossWords :=
  certificates.getD i ((0,0),(0,0),(0,0))

private def test (i j index : ℕ) : Bool :=
  let a := objectiveBounds i
  let b := objectiveBounds j
  decide (b.hi < a.lo) && checkLoss a b (words index)

private theorem test_sound {i j index : ℕ} (ht : test i j index = true) :
    L (model j) < L (model i) ∧ Tight (words index) (L (model i)) (L (model j)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have a := loss_enclosed i
  have b := loss_enclosed j
  exact ⟨b.2.trans_lt ((Rat.cast_lt.mpr ht.1).trans_le a.1),tight a b ht.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem checked :
    (List.range 10).all (fun i => test i (i+1) i) = true ∧ test 0 10 10 = true := by
  decide +kernel

theorem certified_ten (i : ℕ) (hi : i < 10) :
    L (model (i+1)) < L (model i) ∧ Tight (words i) (L (model i)) (L (model (i+1))) :=
  test_sound (List.all_eq_true.mp checked.1 i (List.mem_range.mpr hi))

theorem cumulative :
    L (model 10) < L (model 0) ∧ Tight (words 10) (L (model 0)) (L (model 10)) :=
  test_sound (i := 0) (j := 10) (index := 10) checked.2

end GeneralizedIntervalArithmetic.SigmoidIteration
