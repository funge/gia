import XorConvergence
import XorRateBounds

namespace GeneralizedIntervalArithmetic.XorRate
open XorDescent (Point sizeSq positive error_le)
open XorRateBounds (scale)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open SigmoidBackprop (predict)
open SigmoidXorBatch (X Y)

/-- The norm of the readout is allowed to grow logarithmically in inverse loss. -/
def Region (p : Point) := L p ≤ 1/5800 ∧ sizeSq p ≤ 85 * scale (L p) ^ 2

private theorem entry : Region (model 100000) := by
  obtain ⟨hl,hs⟩ := XorConvergence.entry_bounds
  have hm : 13/4 ≤ scale (L (model 100000)) := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 5800)
      (positive (model 100000)))
    unfold scale XorRateBounds.shift
    linarith only [h,hl]
  exact ⟨hl,hs.trans (by linarith only [pow_le_pow_left₀ (by norm_num) hm 2])⟩

private theorem step (n : ℕ) (hn : 100000 ≤ n) (h : Region (model n)) :
    Region (model (n+1)) ∧ L (model (n+1)) + L (model n)^2/50 ≤ L (model n) := by
  have hy (i : Fin 4) : Y i = 0 ∨ Y i = 1 := by
    fin_cases i <;> norm_num [Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
  have hp := XorConvergence.invariant n hn
  obtain ⟨E,T,he,ht,hc,hd,hg⟩ := XorDescent.progress (model n) hp (scale (L (model n))+1/2)
    (fun i => XorRateBounds.margin (positive _) h.1 (hy i) (error_le _ i))
  rw [show model (n+1) = SigmoidStep.step (1/2) .sum X Y (model n) by
    unfold model; rw [SigmoidIteration.iterate]]
  exact XorRateBounds.propagate (positive _) h.1 hp.2 h.2 (positive _) he ht hc hd hg

theorem invariant (n : ℕ) (hn : 100000 ≤ n) : Region (model n) := by
  induction n,hn using Nat.le_induction with
  | base => exact entry
  | succ n hn ih => exact (step n hn ih).1

theorem quadratic (n : ℕ) (hn : 100000 ≤ n) :
    L (model (n+1)) + L (model n)^2/50 ≤ L (model n) :=
  (step n hn (invariant n hn)).2

private theorem reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y + x^2/50 ≤ x) : 50/x + 1 ≤ 50/y := by
  have hle : y ≤ x := by linarith [sq_nonneg x]
  field_simp
  rw [div_le_div_iff₀ hx hy]
  linarith only [h,mul_le_mul_of_nonneg_left hle hx.le]

/-- Here n counts all updates, including the certified prefix. -/
theorem loss_bound (n : ℕ) (hn : 100000 ≤ n) :
    L (model n) ≤ 50 / ((n:ℝ) + 190000) := by
  rw [le_div_iff₀ (by positivity),mul_comm,← le_div_iff₀ (positive _)]
  induction n,hn using Nat.le_induction with
  | base =>
    rw [le_div_iff₀ (positive _)]
    push_cast
    linarith only [XorConvergence.entry_bounds.1]
  | succ n hn ih =>
    push_cast
    linarith only [ih,reciprocal (positive _) (positive _) (quadratic n hn)]

theorem prediction_bound (n : ℕ) (hn : 100000 ≤ n) (i : Fin 4) :
    |predict (model n) (X i) - Y i| ≤ Real.sqrt (100 / ((n:ℝ) + 190000)) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,show (100:ℝ)/((n:ℝ)+190000) = 2*(50/((n:ℝ)+190000)) by ring]
  exact (error_le _ _).trans (mul_le_mul_of_nonneg_left (loss_bound n hn) (by norm_num))

/-- Sufficient total updates for positive rational loss tolerance ε.
The guarantee starts at the end of the replay. -/
def lossSteps (ε : ℚ) := 100000 + ⌈50 / ε - 290000⌉₊

def predictionSteps (ε : ℚ) := lossSteps (ε^2/2)

/-- Exact inversion of the loss bound, with ceiling and prefix clamp.
This characterizes the certificate, not the first actual crossing. -/
theorem lossSteps_le_iff {ε : ℚ} (hε : 0 < ε) (n : ℕ) :
    lossSteps ε ≤ n ↔ 100000 ≤ n ∧ 50 / ((n:ℝ) + 190000) ≤ (ε:ℝ) := by
  have hp : 0 < (ε:ℝ) := by exact_mod_cast hε
  by_cases hn : 100000 ≤ n
  · have h : lossSteps ε ≤ n ↔ ⌈50 / ε - 290000⌉₊ ≤ n-100000 := by
      unfold lossSteps
      omega
    rw [h,Nat.ceil_le,and_iff_right hn,div_le_iff₀ (by positivity)]
    have hh : (50 / ε - 290000 ≤ ((n-100000:ℕ):ℚ)) ↔
        50 / (ε:ℝ) - 290000 ≤ ((n-100000:ℕ):ℝ) := by
      norm_cast
    rw [hh,Nat.cast_sub hn,sub_le_iff_le_add,div_le_iff₀ hp]
    push_cast
    constructor <;> intro h₁ <;> linarith only [h₁]
  · unfold lossSteps
    omega

theorem loss_after {ε : ℚ} (hε : 0 < ε) {n : ℕ} (hn : lossSteps ε ≤ n) :
    L (model n) ≤ (ε:ℝ) := by
  obtain ⟨h,k⟩ := (lossSteps_le_iff hε n).mp hn
  exact (loss_bound n h).trans k

/-- One budget works simultaneously on all four examples at every
later step, even if their individual errors are not monotone. -/
theorem prediction_after {ε : ℚ} (hε : 0 < ε) {n : ℕ} (hn : predictionSteps ε ≤ n)
    (i : Fin 4) : |predict (model n) (X i) - Y i| ≤ (ε:ℝ) := by
  have h := loss_after (ε := ε^2/2) (by positivity) hn
  push_cast at h
  exact abs_le_of_sq_le_sq ((error_le _ _).trans (by linarith only [h])) (by positivity)

end GeneralizedIntervalArithmetic.XorRate
