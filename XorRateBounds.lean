import XorDescentBounds
import Mathlib.Data.Complex.ExponentialBounds

namespace GeneralizedIntervalArithmetic.XorRateBounds
open LogisticModelInference (sigmoid sigmoid_range)
open XorDescentBounds (delta)
open Real (exp log exp_pos)
noncomputable section

-- The offset leaves room for curvature in the discrete update.
def shift (l : ℝ) := -log (5800*l) / 2
def scale (l : ℝ) := 13/4 + shift l

private theorem shift_nonneg {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/5800) : 0 ≤ shift l := by
  unfold shift
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 5800*l by positivity),hu]

private theorem normalize {l : ℝ} (hl : 0 < l) : l * exp (shift l)^2 = 1/5800 := by
  rw [sq,← Real.exp_add,show shift l + shift l = -log (5800*l) by unfold shift; ring,
    Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

private theorem exp_bound : exp (77/20) ≤ 48 := by
  have h : exp 4 ≤ (2.72:ℝ)^4 := by
    convert pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) 4 using 1
    rw [← Real.exp_nat_mul]; norm_num
  rw [show (77:ℝ)/20 = 4 - 3/20 by norm_num,Real.exp_sub,div_le_iff₀ (exp_pos _)]
  linarith [Real.add_one_le_exp (3/20)]

private theorem negative {z l : ℝ} (hl : 0 < l) (hu : l ≤ 1/5800)
    (he : (sigmoid z)^2 ≤ 2*l) :
    (scale l + 1/2) * (sigmoid z)^2 ≤ -(sigmoid z * SigmoidBackprop.slope (sigmoid z)) * z := by
  have hr := shift_nonneg hl hu
  obtain ⟨hp,hq⟩ := sigmoid_range z
  have h₁ : sigmoid z * exp (shift l) ≤ 1/50 := by
    have h := mul_le_mul_of_nonneg_right he (sq_nonneg (exp (shift l)))
    have hs : (sigmoid z * exp (shift l))^2 ≤ 2/5800 := by
      rw [mul_pow]
      linarith only [h,normalize hl]
    nlinarith only [hs]
  have hz : shift l + 77/20 ≤ -z := by
    by_contra hn
    have h₂ := Real.exp_le_exp.mpr (lt_of_not_ge hn).le
    rw [Real.exp_add] at h₂
    have h₃ : 1 + exp (-z) ≤ 49 * exp (shift l) := by
      linarith only [h₂,hr,Real.add_one_le_exp (shift l),
        mul_le_mul_of_nonneg_left exp_bound (exp_pos (shift l)).le]
    have h₄ : sigmoid z * (1 + exp (-z)) = 1 := by
      rw [sigmoid,Real.exp_neg]
      have := exp_pos z
      field_simp
      ring
    linarith only [h₁,h₄,mul_le_mul_of_nonneg_left h₃ hp.le]
  have h₅ : shift l + 77/20 ≤ 4 * exp (shift l) := by
    linarith only [hr,Real.add_one_le_exp (shift l)]
  have hm : scale l + 1/2 ≤ (1-sigmoid z)*(-z) := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hq.le),
      mul_le_mul_of_nonneg_left h₅ hp.le,h₁]
  unfold SigmoidBackprop.slope
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (sigmoid z))]

/-- The logit margin weighted by the output slope grows with log inverse loss. -/
theorem margin {z y l : ℝ} (hl : 0 < l) (hu : l ≤ 1/5800) (hy : y = 0 ∨ y = 1)
    (he : (sigmoid z - y)^2 ≤ 2*l) :
    (scale l + 1/2) * (sigmoid z - y)^2 ≤ -delta z y * z := by
  rcases hy with rfl|rfl
  · simp only [delta,sub_zero] at he ⊢
    exact negative hl hu he
  · have hc : sigmoid (-z) = 1 - sigmoid z := by
      unfold sigmoid
      rw [Real.exp_neg]
      have := exp_pos z
      field_simp
      ring
    have h := negative (z := -z) hl hu (by rw [hc]; linarith only [he])
    rw [hc] at h
    unfold delta SigmoidBackprop.slope
    unfold SigmoidBackprop.slope at h
    linarith only [h]

-- The loss decays exponentially as a function of the shift, while
-- this curvature term grows only cubically after dividing by loss.
private theorem curvature {l s : ℝ} (hl : 0 < l) (hu : l ≤ 1/5800)
    (hs : s ≤ 85 * scale l ^ 2) :
    3/4*l*s*(scale l + 1/2) ≤ 9/20 := by
  have hr := shift_nonneg hl hu
  have hm : 0 ≤ scale l := by unfold scale; linarith
  let a := exp (2 * shift l / 3)
  have ha : 0 < a := exp_pos _
  have h₁ : scale l ≤ 13/4 * a := by
    unfold scale a
    linarith only [hr,Real.add_one_le_exp (2 * shift l / 3)]
  have h₂ : scale l + 1/2 ≤ 15/4 * a := by
    unfold scale a
    linarith only [hr,Real.add_one_le_exp (2 * shift l / 3)]
  have h₃ : l * a^3 = 1/5800 := by
    unfold a
    rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ)*(2*shift l/3) = shift l + shift l by push_cast; ring,
      Real.exp_add,← sq]
    exact normalize hl
  calc
    _ ≤ 3/4*l*(85*(13/4*a)^2)*(15/4*a) := by
      have hs' : s ≤ 85*(13/4*a)^2 := hs.trans (by gcongr)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs' (by positivity)) h₂
        (by positivity) (by positivity)
    _ ≤ _ := by linarith only [h₃]

private theorem log_step {l b : ℝ} (hl : 0 < l) (hb : 0 < b) :
    l-b ≤ 2*l*(scale b - scale l) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb hl)
  rw [Real.log_div hb.ne' hl.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hl.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hl.ne'] at hh
  unfold scale shift
  rw [Real.log_mul (by norm_num) hb.ne',Real.log_mul (by norm_num) hl.ne']
  linarith only [hh]

-- Pay for the increase in the readout norm with the increase in log
-- inverse loss. The half-unit margin surplus covers both discretization
-- and the squared length of the step.
private theorem growth {m u l s t e : ℝ}
    (hl : 0 < l) (hu : l ≤ 1/5800) (hm : 13/4 ≤ m)
    (he : 0 ≤ e) (ht : (m+1/2)*l ≤ t) (hc : t^2 ≤ 85*m^2*e)
    (hk : 3/4*l*s*(m+1/2) ≤ 9/20)
    (hd : (2 - 3/2*l*s)*e ≤ 2*l*(u-m)) :
    2*t + e ≤ 85*(u^2-m^2) := by
  have hm₀ : 0 < m := by linarith
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ (m+1/2)*l).trans ht
  have h₁ : (m+1/2)*l ≤ 17/2*m := by
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ m+1/2),hm]
  have h₂ : 2*t + e ≤ 170*m*(u-m) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m+1/2)*l by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht ht₀,hc,mul_le_mul_of_nonneg_right h₁ he,
      mul_le_mul_of_nonneg_right hk (mul_nonneg hm₀.le he),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ m*(m+1/2) by positivity)]
  linarith only [h₂,sq_nonneg (u-m)]

/-- Preserve the logarithmic readout bound and gain at least L²/50. -/
theorem propagate {l b s s' t e : ℝ}
    (hl : 0 < l) (hu : l ≤ 1/5800) (hp : l*s ≤ 1/5) (hs : s ≤ 85 * scale l ^ 2)
    (hb : 0 < b) (he : 0 ≤ e) (ht : (scale l+1/2)*l ≤ t) (hc : t^2 ≤ s*e)
    (hd : b ≤ l - (2 - 3/2*l*s)*e) (hg : s' ≤ s + 2*t + e) :
    (b ≤ 1/5800 ∧ s' ≤ 85 * scale b ^ 2) ∧ b + l^2/50 ≤ l := by
  have hm : 13/4 ≤ scale l := le_add_of_nonneg_right (shift_nonneg hl hu)
  have hm₀ : 0 < scale l := by linarith
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hs he)
  have g := growth hl hu hm he ht hc' (curvature hl hu hs)
    (show (2-3/2*l*s)*e ≤ 2*l*(scale b - scale l) by linarith only [hd,log_step hl hb])
  have rate : l^2 ≤ 85*e := by
    have h₁ : scale l*l ≤ t := by linarith only [ht,hl]
    have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans hc'
    apply le_of_mul_le_mul_left _ (show 0 < (scale l)^2 by positivity)
    linarith only [h₂]
  have dec : b + l^2/50 ≤ l := by
    linarith only [hd,rate,mul_le_mul_of_nonneg_right hp he]
  exact ⟨⟨by linarith only [dec,hu,sq_nonneg l],by linarith only [g,hg,hs]⟩,dec⟩

end
end GeneralizedIntervalArithmetic.XorRateBounds
