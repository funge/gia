import XorGridReplay
import XorGridStep
import XorLossComparison

namespace GeneralizedIntervalArithmetic.XorTenThousand
open XorGrid
open SigmoidIteration (model)
open SigmoidXorStep (L Tight read)
open SigmoidXorBatch (X Y)
open XorLossComparison (relative within_sound)

def history (i : ℕ) := walk start i
noncomputable def binary (i : ℕ) := stored (history i)

private theorem walk_add (s : State) (m n : ℕ) : walk s (m+n) = walk (walk s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,walk,walk,ih]

private theorem verify_add (s : State) (m n : ℕ) :
    verify s (m+n) = (verify s m && verify (walk s m) n) := by
  induction n with
  | zero => simp [verify]
  | succ n ih => rw [Nat.add_succ,verify,ih,walk_add,verify.eq_2 (walk s m),Bool.and_assoc]

-- The exact update is defined at every step, even before any of the
-- binary64 checks. The rounded path additionally requires the replay.
theorem enclosed (i : ℕ) : Covers realBits (history i).1 (model i) := by
  induction i with
  | zero => exact initial_sound
  | succ i ih => exact advance_sound ih

theorem linked (k : ℕ) (hk : k ≤ 1000) :
    history (k*10) = checkpoint k ∧ verify start (k*10) = true := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨eq,h⟩ := ih (by omega)
    have cert := blocks k (by omega)
    simp only [block,Bool.and_eq_true,decide_eq_true_eq] at cert
    unfold history at eq ⊢
    rw [Nat.succ_mul,walk_add,verify_add,eq,h,cert.1,cert.2]
    exact ⟨rfl,rfl⟩

theorem checked (i : ℕ) (hi : i < 10000) : check (history i) = true := by
  have h : verify start 10000 = true := (linked 1000 le_rfl).2
  have e : 10000 = i+1+(10000-(i+1)) := by omega
  rw [e,verify_add,verify] at h
  exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2

theorem transition (i : ℕ) (hi : i < 10000) (j : Fin 7) :
    let t := updates (history i) j
    t.initial = words (history i) j ∧ t.updated = words (history (i+1)) j ∧
    Binary64Step.ValidEven (read (binary i) j)
      (read (SigmoidBatch.grad .sum X Y (binary i)) j) t :=
  arithmetic (checked i hi) j

theorem certified (i : ℕ) (hi : i < 10000) :
    (L (model (i+1)) < L (model i) ∧
      Tight (realReport (history i) (history (i+1))) (L (model i)) (L (model (i+1)))) ∧
    (L (binary (i+1)) < L (binary i) ∧
      Tight (wordReport (history i) (history (i+1))) (L (binary i)) (L (binary (i+1)))) ∧
    |L (model i) - L (binary i)| < 5/10^17 ∧
    |L (model (i+1)) - L (binary (i+1))| < 5/10^17 :=
  scores (enclosed i) (checked i hi)

def lastState := checkpoint 1000
def lastLoss := (realBatch lastState).1
def realWords := realReport start lastState
def binaryWords := wordReport start lastState

private theorem final_real : Enc realBits lastLoss (L (model 10000)) := by
  have h := enclosed 10000
  rw [show history 10000 = lastState from (linked 1000 le_rfl).1] at h
  exact (batch_sound h).1

set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

private theorem final_stored : Enc wordBits (wordBatch lastState).1 (L (binary 10000)) := by
  unfold binary
  rw [show history 10000 = lastState from (linked 1000 le_rfl).1]
  exact stored_loss (s := lastState) (by decide +kernel)

theorem narrow : Enc realBits lastLoss (L (model 10000)) ∧
    val realBits lastLoss.2 - val realBits lastLoss.1 < 1/10^30 := by
  refine ⟨final_real,?_⟩
  have h : (lastLoss.2 - lastLoss.1)*10^30 < (scale realBits:ℤ) := by decide +kernel
  have hr : ((lastLoss.2:ℝ) - lastLoss.1)*10^30 < (scale realBits:ℝ) := by exact_mod_cast h
  unfold val
  rw [← sub_div,div_lt_div_iff₀ (pos _) (by norm_num),one_mul]
  exact hr

theorem cumulative :
    (L (model 10000) < L (model 0) ∧ Tight realWords (L (model 0)) (L (model 10000))) ∧
    (L (binary 10000) < L (binary 0) ∧ Tight binaryWords (L (binary 0)) (L (binary 10000))) :=
  ⟨descent (batch_sound initial_sound).1 final_real (by decide +kernel),
   descent (stored_loss (s := start) (by decide +kernel)) final_stored (by decide +kernel)⟩

-- The sign of the gap at 1,000 steps has reversed.
theorem final_gap :
    let d := L (model 10000) - L (binary 10000)
    2/10^18 < d ∧ d < 4/10^18 := by
  have h := within_sound (a := realWords.2.1) (b := binaryWords.2.1)
    (l := 2/10^18) (u := 4/10^18) cumulative.1.2.2.1 cumulative.2.2.2.1 (by decide +kernel)
  simpa using h

theorem relative_decrease :
    let fraction := fun x y : ℝ => (x-y)/x
    let exactRun := fraction (L (model 0)) (L (model 10000))
    let storedRun := fraction (L (binary 0)) (L (binary 10000))
    (935034/1000000 < exactRun ∧ exactRun < 935035/1000000) ∧
    (935034/1000000 < storedRun ∧ storedRun < 935035/1000000) :=
  ⟨relative 935034 935035 cumulative.1.2 (by decide +kernel),
   relative 935034 935035 cumulative.2.2 (by decide +kernel)⟩

private def improves (p : ℕ) (a b : Five I) (i : Fin 4) :=
  let u := (exampleLoss p b i).2
  u < (exampleLoss p a i).1 ∧ u*1000000 < 578*(scale p:ℤ)

private theorem improved {p : ℕ} {a b : Five I} {q r : SigmoidBackprop.Params ℝ 2 1}
    (ha : Covers p a q) (hb : Covers p b r) (i : Fin 4) (h : improves p a b i) :
    SigmoidBackprop.loss (X i) (Y i) r < SigmoidBackprop.loss (X i) (Y i) q ∧
    |SigmoidBackprop.predict r (X i) - Y i| < 34/1000 := by
  have l := (example_sound ha i).1
  have u := (example_sound hb i).2
  constructor
  · apply lt_of_mul_lt_mul_right _ (pos p).le
    exact lt_of_le_of_lt u (lt_of_lt_of_le (by exact_mod_cast h.1) l)
  · have e : ((exampleLoss p b i).2:ℝ)*1000000 < 578*(scale p:ℝ) := by
      exact_mod_cast h.2
    have lt : SigmoidBackprop.loss (X i) (Y i) r < 578/1000000 := by
      apply lt_of_mul_lt_mul_right _ (pos p).le
      linarith only [u,e]
    unfold SigmoidBackprop.loss at lt
    rw [abs_lt]
    constructor <;> nlinarith only [lt]

-- The batch decrease alone would not imply an improvement on every row.
theorem all_improved (i : Fin 4) :
    let better := fun q r : SigmoidBackprop.Params ℝ 2 1 =>
      SigmoidBackprop.loss (X i) (Y i) r < SigmoidBackprop.loss (X i) (Y i) q ∧
      |SigmoidBackprop.predict r (X i) - Y i| < 34/1000
    better (model 0) (model 10000) ∧ better (binary 0) (binary 10000) := by
  have h := enclosed 10000
  have e : history 10000 = lastState := (linked 1000 le_rfl).1
  rw [e] at h
  unfold binary
  rw [e]
  constructor
  · apply improved initial_sound h
    unfold improves
    fin_cases i <;> decide +kernel
  · apply improved (storage (s := start) (by decide +kernel))
      (storage (s := lastState) (by decide +kernel))
    unfold improves
    fin_cases i <;> decide +kernel

end GeneralizedIntervalArithmetic.XorTenThousand
