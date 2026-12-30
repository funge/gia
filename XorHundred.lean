import XorHundredBinary
import XorHundredReal

namespace GeneralizedIntervalArithmetic.XorHundred
open SigmoidXorStep SigmoidXorTraining

private theorem link {s : State} {xs : List Record} (hc : Chain s xs)
    (i : ℕ) (hi : i < xs.length) :
    Valid (finish s (xs.take i)) xs[i] ∧
    finish s (xs.take (i+1)) = advance xs[i] := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [Chain] at hc
    cases i with
    | zero => exact ⟨hc.1,rfl⟩
    | succ i =>
      have h : i < rest.length := by simpa using hi
      simpa only [List.take_succ_cons,finish,List.getElem_cons_succ] using
        ih hc.2 i h

open Binary64Step (value)

private theorem decoded {w : ℕ} {x : ℝ} (h : Binary64.real w = some x) :
    (value w : ℝ) = x := by
  cases e : Binary64.decode w <;> simp [Binary64.real,value,e] at *
  exact h

private theorem endpoints {a : ℕ × ℕ} {x : ℝ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x}) :
    (value a.1 : ℝ) ≤ x ∧ x ≤ (value a.2 : ℝ) := by
  obtain ⟨l,u,hl,hu,hx,_⟩ := ha
  rw [decoded hl, decoded hu]
  exact hx (Set.mem_singleton x)

-- Only use these rational comparisons with independently certified endpoints.
private def within (l u : ℚ) (a b : ℕ × ℕ) : Bool :=
  decide (l < value a.1 - value b.2 ∧ value a.2 - value b.1 < u)

private theorem within_sound {a b : ℕ × ℕ} {x y : ℝ} {l u : ℚ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x})
    (hb : GradientOptimal.Tightest ⟨b.1,b.2⟩ {y}) (h : within l u a b = true) :
    (l : ℝ) < x-y ∧ x-y < (u : ℝ) := by
  obtain ⟨al,au⟩ := endpoints ha
  obtain ⟨bl,bu⟩ := endpoints hb
  simp only [within,decide_eq_true_eq] at h
  constructor
  · refine lt_of_lt_of_le ?_ (sub_le_sub al bu)
    exact_mod_cast h.1
  · refine lt_of_le_of_lt (sub_le_sub au bl) ?_
    exact_mod_cast h.2

private def close := within (-5/10^17) (5/10^17)

private theorem agrees {a b : ℕ × ℕ} {x y : ℝ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x})
    (hb : GradientOptimal.Tightest ⟨b.1,b.2⟩ {y}) (h : close a b = true) :
    |x-y| < 5/10^17 := by
  rw [abs_lt]
  simpa [neg_div] using within_sound ha hb (l := -5/10^17) (u := 5/10^17) h

private theorem differences {a b : LossWords} {x y z t : ℝ}
    (ha : Tight a x y) (hb : Tight b z t)
    (h : (close a.1 b.1 && close a.2.1 b.2.1) = true) :
    |x-z| < 5/10^17 ∧ |y-t| < 5/10^17 := by
  simp only [Bool.and_eq_true] at h
  exact ⟨agrees ha.1 hb.1 h.1,agrees ha.2.1 hb.2.1 h.2⟩

/-- The old model of step i is the result of the first i updates. -/
theorem transition (i : ℕ) (hi : i < 100) :
    let h : i < XorHundredBinary.records.length := by rwa [XorHundredBinary.certified.1]
    Valid (XorHundredBinary.state i) XorHundredBinary.records[i] ∧
      XorHundredBinary.state (i+1) = advance XorHundredBinary.records[i] :=
  link XorHundredBinary.certified.2 i (by rwa [XorHundredBinary.certified.1])

private def aligned (i : Fin 100) : Bool :=
  let h : i.val < XorHundredBinary.records.length := by rw [XorHundredBinary.certified.1]; exact i.isLt
  let a := XorHundredReal.row i.val
  let b := XorHundredBinary.records[i.val].2.2
  close a.1 b.1 && close a.2.1 b.2.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem aligned_all : (List.finRange 100).all aligned = true := by
  decide +kernel

/-- Absolute loss discrepancy, including both initial storage and
subsequent rounding, at both ends of every step. -/
theorem loss_gap (i : ℕ) (hi : i < 100) :
    |L (SigmoidIteration.model i) - loss (XorHundredBinary.state i)| < 5/10^17 ∧
    |L (SigmoidIteration.model (i+1)) - loss (XorHundredBinary.state (i+1))| < 5/10^17 := by
  obtain ⟨valid,eq⟩ := transition i hi
  rw [eq]
  exact differences (XorHundredReal.certified i hi).2 valid.2.2.2
    (List.all_eq_true.mp aligned_all ⟨i,hi⟩ (List.mem_finRange _))

/-- The gap at the last step is strictly positive, even allowing for
the full widths of both binary64 enclosures. -/
theorem final_gap :
    let d := L (SigmoidIteration.model 100) - loss (finish start XorHundredBinary.records)
    1/10^17 < d ∧ d < 3/10^17 := by
  have h := within_sound (a := (XorHundredReal.row 100).2.1) (b := XorHundredBinary.total.2.1)
    (l := 1/10^17) (u := 3/10^17) XorHundredReal.cumulative.2.2.1
    XorHundredBinary.tightest.2.1 (by decide +kernel)
  simpa using h

private theorem relative {a : LossWords} {x y : ℝ} (ha : Tight a x y)
    (h : 138745 * value a.1.2 < 1000000 * value a.2.2.1 ∧
      1000000 * value a.2.2.2 < 138746 * value a.1.1) :
    138745/1000000 < (x-y)/x ∧ (x-y)/x < 138746/1000000 := by
  obtain ⟨l,u⟩ := endpoints (a := a.1) ha.1
  obtain ⟨p,q⟩ := endpoints (a := a.2.2) ha.2.2
  have hl : 138745 * (value a.1.2 : ℝ) < 1000000 * value a.2.2.1 := by exact_mod_cast h.1
  have hu : 1000000 * (value a.2.2.2 : ℝ) < 138746 * value a.1.1 := by exact_mod_cast h.2
  have hx : 0 < x := by linarith
  rw [lt_div_iff₀ hx,div_lt_iff₀ hx]
  constructor <;> linarith

/-- Both reductions are strictly between 13.8745% and 13.8746%. -/
theorem relative_decrease :
    let fraction := fun x y : ℝ => (x-y)/x
    let exactRun := fraction (L (SigmoidIteration.model 0)) (L (SigmoidIteration.model 100))
    let storedRun := fraction (loss start) (loss (finish start XorHundredBinary.records))
    (138745/1000000 < exactRun ∧ exactRun < 138746/1000000) ∧
    (138745/1000000 < storedRun ∧ storedRun < 138746/1000000) :=
  ⟨relative XorHundredReal.cumulative.2 (by decide +kernel),
    relative XorHundredBinary.tightest (by decide +kernel)⟩

end GeneralizedIntervalArithmetic.XorHundred
