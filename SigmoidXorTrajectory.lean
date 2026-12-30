import SigmoidIteration

namespace GeneralizedIntervalArithmetic.SigmoidXorTrajectory
open SigmoidIteration SigmoidXorBatch SigmoidXorStep

def advance (degree bits : ℕ) (s : Box 2 1) :=
  store (SigmoidStep.boxStep degree bits (1/2) .sum s.view inputs targets)

def objective (degree bits : ℕ) (s : Box 2 1) :=
  SigmoidStep.evaluate degree bits .sum s.view inputs targets

-- Updated boxes lie on a dyadic grid. This compact serialization is
-- only a proposal. Each decoded state must equal the full computed box.
abbrev Snapshot := List (ℤ × ℤ)

private def encode (bits : ℕ) (s : Box 2 1) : Snapshot :=
  let f := fun x : ℚ => x.num * 2^bits / x.den
  (List.finRange 7).map fun i =>
    let a := SigmoidBatch.select (.point 0) s.view (entry i)
    (f a.lo,f a.hi)

private def decode (bits : ℕ) (s : Snapshot) : Box 2 1 :=
  let f := fun i =>
    let (l,u) := s.getD i (0,0)
    let a : ℚ := l / 2^bits
    let b : ℚ := u / 2^bits
    if h : a ≤ b then (⟨a,b,h⟩ : QInterval) else .point 0
  ⟨#v[f 0,f 1],#v[#v[f 2,f 3]],#v[f 4],#v[f 5],f 6⟩

abbrev Data := List Snapshot × List LossWords

/-- A single forward traversal produces candidate boxes and loss words.
The last row compares the published model with the final one. -/
def generate (degree bits n : ℕ) (seed : Box 2 1 := box 0) : Data := Id.run do
  let mut state := seed
  let first := objective degree bits (box 0)
  let mut prev := objective degree bits seed
  let mut rows := #[]
  let mut states := #[]
  for _ in List.range n do
    state := advance degree bits state
    states := states.push (encode bits state)
    let cur := objective degree bits state
    rows := rows.push (proposals prev cur)
    prev := cur
  return (states.toList,(rows.push (proposals first prev)).toList)

def row (data : Data) (k : ℕ) : LossWords :=
  data.2.getD k ((0,0),(0,0),(0,0))

def state (bits : ℕ) (data : Data) : ℕ → Box 2 1
  | 0 => box 0
  | i+1 => decode bits (data.1.getD i [])

deriving instance DecidableEq for QInterval
deriving instance DecidableEq for Box

variable (degree bits : ℕ) (data : Data)

def test (i j index : ℕ) : Bool :=
  let a := objective degree bits (state bits data i)
  let b := objective degree bits (state bits data j)
  decide (b.hi < a.lo) && checkLoss a b (row data index)

def link (i : ℕ) :=
  decide (state bits data (i+1) = advance degree bits (state bits data i)) &&
    test degree bits data i (i+1) i

variable {degree bits data} {n : ℕ}

/-- Every checkpoint agrees with uninterrupted interval iteration. -/
theorem replay (checked : ∀ i < n, link degree bits data i = true)
    (i : ℕ) (hi : i ≤ n) :
    state bits data i = enclose degree bits (1/2) .sum inputs targets
      (SigmoidGradient.singleton SigmoidXor.parameters) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := checked i hi
    simp only [link,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1,ih (by omega)]
    rfl

theorem enclosed (checked : ∀ i < n, link degree bits data i = true)
    (i : ℕ) (hi : i ≤ n) :
    SigmoidGradient.Contains (state bits data i).view (model i) := by
  rw [replay checked i hi]
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    enclose_sound degree bits (1/2) .sum SigmoidXorBatch.inBox targets
      (SigmoidGradient.singleton_sound SigmoidXor.parameters) i

theorem test_sound (checked : ∀ i < n, link degree bits data i = true)
    {i j index : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (ht : test degree bits data i j index = true) :
    L (model j) < L (model i) ∧ Tight (row data index) (L (model i)) (L (model j)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h (k : ℕ) (hk : k ≤ n) :
      (objective degree bits (state bits data k)).Contains (L (model k)) :=
    SigmoidStep.evaluate_sound degree bits .sum (enclosed checked k hk) SigmoidXorBatch.inBox targets
  have a := h i hi
  have b := h j hj
  exact ⟨b.2.trans_lt ((Rat.cast_lt.mpr ht.1).trans_le a.1),tight a b ht.2⟩

theorem certified (checked : ∀ i < n, link degree bits data i = true) (i : ℕ) (hi : i < n) :
    L (model (i+1)) < L (model i) ∧ Tight (row data i) (L (model i)) (L (model (i+1))) :=
  test_sound checked hi.le hi (Bool.and_eq_true _ _ |>.mp (checked i hi)).2

end GeneralizedIntervalArithmetic.SigmoidXorTrajectory
