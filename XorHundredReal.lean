import SigmoidIteration

namespace GeneralizedIntervalArithmetic.XorHundredReal
open SigmoidIteration SigmoidXorBatch SigmoidXorStep

private def advance (s : Box 2 1) :=
  store (SigmoidStep.boxStep 19 88 (1/2) .sum s.view inputs targets)

private def objective (s : Box 2 1) :=
  SigmoidStep.evaluate 19 88 .sum s.view inputs targets

-- Updated boxes lie on the 88-bit grid. This compact serialization is
-- only a proposal. Each decoded state must equal the full computed box.
private abbrev Snapshot := List (ℤ × ℤ)

private def encode (s : Box 2 1) : Snapshot :=
  let f := fun x : ℚ => x.num * 2^88 / x.den
  (List.finRange 7).map fun i =>
    let a := SigmoidBatch.select (.point 0) s.view (entry i)
    (f a.lo,f a.hi)

private def decode (s : Snapshot) : Box 2 1 :=
  let f := fun i =>
    let (l,u) := s.getD i (0,0)
    let a : ℚ := l / 2^88
    let b : ℚ := u / 2^88
    if h : a ≤ b then (⟨a,b,h⟩ : QInterval) else .point 0
  ⟨#v[f 0,f 1],#v[#v[f 2,f 3]],#v[f 4],#v[f 5],f 6⟩

private def generate (n : ℕ) : List Snapshot × List LossWords := Id.run do
  let mut state := box 0
  let first := objective state
  let mut prev := first
  let mut rows := #[]
  let mut states := #[]
  for _ in List.range n do
    state := advance state
    states := states.push (encode state)
    let cur := objective state
    rows := rows.push (proposals prev cur)
    prev := cur
  return (states.toList,(rows.push (proposals first prev)).toList)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def data : List Snapshot × List LossWords := eval% (generate 100)

def certificates := data.2

def row (k : ℕ) : LossWords :=
  certificates.getD k ((0,0),(0,0),(0,0))

private def state : ℕ → Box 2 1
  | 0 => box 0
  | i+1 => decode (data.1.getD i [])

private def test (i j index : ℕ) : Bool :=
  let a := objective (state i)
  let b := objective (state j)
  decide (b.hi < a.lo) && checkLoss a b (row index)

deriving instance DecidableEq for QInterval
deriving instance DecidableEq for Box

private def link (i : ℕ) :=
  decide (state (i+1) = advance (state i)) && test i (i+1) i

private def block (m : ℕ) := (List.range 10).all (fun j => link (m+j))

section
-- Bound peak memory by resetting the kernel reduction cache every ten steps.
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem b0 : block 0 = true := by decide +kernel
private theorem b10 : block 10 = true := by decide +kernel
private theorem b20 : block 20 = true := by decide +kernel
private theorem b30 : block 30 = true := by decide +kernel
private theorem b40 : block 40 = true := by decide +kernel
private theorem b50 : block 50 = true := by decide +kernel
private theorem b60 : block 60 = true := by decide +kernel
private theorem b70 : block 70 = true := by decide +kernel
private theorem b80 : block 80 = true := by decide +kernel
private theorem b90 : block 90 = true := by decide +kernel

private theorem total : test 0 100 100 = true := by decide +kernel

end

private theorem checked (i : ℕ) (hi : i < 100) :
    state (i+1) = advance (state i) ∧ test i (i+1) i = true := by
  have hb (j : Fin 10) : block (10*j.val) = true := by
    fin_cases j
    · exact b0
    · exact b10
    · exact b20
    · exact b30
    · exact b40
    · exact b50
    · exact b60
    · exact b70
    · exact b80
    · exact b90
  have h := List.all_eq_true.mp (hb ⟨i/10,by omega⟩) (i%10) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod,link,Bool.and_eq_true,decide_eq_true_eq] using h

private theorem replay (i : ℕ) (hi : i ≤ 100) : state i = box i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [(checked i hi).1,ih (by omega)]
    rfl

private theorem test_sound {i j index : ℕ} (hi : i ≤ 100) (hj : j ≤ 100)
    (ht : test i j index = true) :
    L (model j) < L (model i) ∧ Tight (row index) (L (model i)) (L (model j)) := by
  simp only [test,replay i hi,replay j hj,Bool.and_eq_true,decide_eq_true_eq] at ht
  have a := loss_enclosed i
  have b := loss_enclosed j
  exact ⟨b.2.trans_lt ((Rat.cast_lt.mpr ht.1).trans_le a.1),tight a b ht.2⟩

theorem certified (i : ℕ) (hi : i < 100) :
    L (model (i+1)) < L (model i) ∧ Tight (row i) (L (model i)) (L (model (i+1))) :=
  test_sound hi.le hi (checked i hi).2

theorem cumulative :
    L (model 100) < L (model 0) ∧ Tight (row 100) (L (model 0)) (L (model 100)) :=
  test_sound (i := 0) (j := 100) (index := 100) (by decide) le_rfl total

end GeneralizedIntervalArithmetic.XorHundredReal
