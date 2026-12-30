import XorLongReplay
import XorLongStep
import XorLossComparison

namespace GeneralizedIntervalArithmetic.XorHundredThousand
open XorGrid (Covers State Enc val scale pos words stored sampleWith sample_sound)
open XorFast
open SigmoidIteration (model)
open SigmoidXorStep (L Tight read)
open SigmoidXorBatch (X Y)
open XorLossComparison (relative within_sound)

def history (i : ℕ) := advance init i
noncomputable def binary (i : ℕ) := stored (history i)

-- The exact update is defined at every step, even before any of the
-- binary64 checks. The rounded path additionally requires the replay.
theorem enclosed (i : ℕ) : Covers P (history i).1 (model i) := by
  induction i with
  | zero => exact initial
  | succ i ih => exact update ih

theorem linked : history 100000 = seed18 :=
  (replay_sound uninterrupted).1

theorem checked (i : ℕ) (hi : i < 100000) : chk (history i) = true :=
  (replay_sound uninterrupted).2 i hi

theorem transition (i : ℕ) (hi : i < 100000) (j : Fin 7) :
    let t := updates (history i) j
    t.initial = words (history i) j ∧ t.updated = words (history (i+1)) j ∧
    Binary64Step.ValidEven (read (binary i) j)
      (read (SigmoidBatch.grad .sum X Y (binary i)) j) t :=
  arithmetic (checked i hi) j

theorem certified (i : ℕ) (hi : i < 100000) :
    (L (model (i+1)) < L (model i) ∧
      Tight (realReport (history i) (history (i+1))) (L (model i)) (L (model (i+1)))) ∧
    (L (binary (i+1)) < L (binary i) ∧
      Tight (wordReport (history i) (history (i+1))) (L (binary i)) (L (binary (i+1)))) ∧
    |L (model i) - L (binary i)| < 5/10^17 ∧
    |L (model (i+1)) - L (binary (i+1))| < 5/10^17 :=
  scores (enclosed i) (checked i hi)

def lastState := seed18
def lastLoss := (rb lastState).1
def realWords := realReport init lastState
def binaryWords := wordReport init lastState

private theorem final_real : Enc P lastLoss (L (model 100000)) := by
  have h := enclosed 100000
  rw [show history 100000 = lastState from linked] at h
  exact (batch h).1

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

private theorem final_stored : Enc Q (wb lastState).1 (L (binary 100000)) := by
  unfold binary
  rw [show history 100000 = lastState from linked]
  exact stored_loss (s := lastState) (by decide +kernel)

theorem narrow : Enc P lastLoss (L (model 100000)) ∧
    val P lastLoss.2 - val P lastLoss.1 < 1/10^32 := by
  refine ⟨final_real,?_⟩
  have h : (lastLoss.2 - lastLoss.1)*10^32 < (scale P:ℤ) := by decide +kernel
  have hr : ((lastLoss.2:ℝ) - lastLoss.1)*10^32 < (scale P:ℝ) := by exact_mod_cast h
  unfold val
  rw [← sub_div,div_lt_div_iff₀ (pos _) (by norm_num),one_mul]
  exact hr

theorem cumulative :
    (L (model 100000) < L (model 0) ∧ Tight realWords (L (model 0)) (L (model 100000))) ∧
    (L (binary 100000) < L (binary 0) ∧ Tight binaryWords (L (binary 0)) (L (binary 100000))) :=
  ⟨XorGrid.descent (shrink_sound (batch initial).1) (shrink_sound final_real) (by decide +kernel),
   XorGrid.descent (stored_loss (s := init) (by decide +kernel)) final_stored (by decide +kernel)⟩

-- At 10,000 steps the stored loss was lower. Here the order is reversed.
theorem final_gap :
    let d := L (binary 100000) - L (model 100000)
    9/10^18 < d ∧ d < 10/10^18 := by
  have h := within_sound (b := realWords.2.1) (a := binaryWords.2.1)
    (l := 9/10^18) (u := 10/10^18) cumulative.2.2.2.1 cumulative.1.2.2.1 (by decide +kernel)
  simpa using h

theorem relative_decrease :
    let fraction := fun x y : ℝ => (x-y)/x
    let exactRun := fraction (L (model 0)) (L (model 100000))
    let storedRun := fraction (L (binary 0)) (L (binary 100000))
    (993553/1000000 < exactRun ∧ exactRun < 993554/1000000) ∧
    (993553/1000000 < storedRun ∧ storedRun < 993554/1000000) :=
  ⟨relative 993553 993554 cumulative.1.2 (by decide +kernel),
   relative 993553 993554 cumulative.2.2 (by decide +kernel)⟩

private def exampleLoss (p : ℕ) (m : XorGrid.Five XorGrid.I) (i : Fin 4) :=
  (sampleWith (act p) p m i).loss

private def improves (p : ℕ) (a b : XorGrid.Five XorGrid.I) (i : Fin 4) :=
  let u := (exampleLoss p b i).2
  u < (exampleLoss p a i).1 ∧ u*2000000 < 121*(scale p:ℤ)

private theorem improved {p : ℕ} {a b : XorGrid.Five XorGrid.I} {q r : SigmoidBackprop.Params ℝ 2 1}
    (ha : Covers p a q) (hb : Covers p b r) (i : Fin 4) (h : improves p a b i) :
    SigmoidBackprop.loss (X i) (Y i) r < SigmoidBackprop.loss (X i) (Y i) q ∧
    |SigmoidBackprop.predict r (X i) - Y i| < 11/1000 := by
  have l := (sample_sound (act p) act_sound ha i).1.1
  have u := (sample_sound (act p) act_sound hb i).1.2
  constructor
  · apply lt_of_mul_lt_mul_right _ (pos p).le
    exact lt_of_le_of_lt u (lt_of_lt_of_le (by exact_mod_cast h.1) l)
  · have e : ((exampleLoss p b i).2:ℝ)*2000000 < 121*(scale p:ℝ) := by
      exact_mod_cast h.2
    have lt : SigmoidBackprop.loss (X i) (Y i) r < 121/2000000 := by
      apply lt_of_mul_lt_mul_right _ (pos p).le
      unfold exampleLoss at e
      linarith only [u,e]
    unfold SigmoidBackprop.loss at lt
    rw [abs_lt]
    constructor <;> nlinarith only [lt]

-- The batch decrease alone would not imply an improvement on every row.
theorem all_improved (i : Fin 4) :
    let better := fun q r : SigmoidBackprop.Params ℝ 2 1 =>
      SigmoidBackprop.loss (X i) (Y i) r < SigmoidBackprop.loss (X i) (Y i) q ∧
      |SigmoidBackprop.predict r (X i) - Y i| < 11/1000
    better (model 0) (model 100000) ∧ better (binary 0) (binary 100000) := by
  have h := enclosed 100000
  have e : history 100000 = lastState := linked
  rw [e] at h
  unfold binary
  rw [e]
  constructor
  · apply improved initial h
    unfold improves
    fin_cases i <;> decide +kernel
  · apply improved (stored_box (s := init) (by decide +kernel))
      (stored_box (s := lastState) (by decide +kernel))
    unfold improves
    fin_cases i <;> decide +kernel

end GeneralizedIntervalArithmetic.XorHundredThousand
