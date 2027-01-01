import XorBridgeGrid

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail.Series
noncomputable section

def real (n : ℤ) := val prec n

variable {a b : I} {x y : ℝ}

theorem real_mono {i j : ℤ} (h : i ≤ j) : real i ≤ real j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (pos prec).le

theorem real_pos {i : ℤ} (h : 0 < i) : 0 < real i :=
  div_pos (by exact_mod_cast h) (pos prec)

theorem real_add (i j : ℤ) : real (i+j)=real i+real j := by simp [real,val,add_div]
theorem real_sub (i j : ℤ) : real (i-j)=real i-real j := by simp [real,val,sub_div]
theorem real_neg (i : ℤ) : real (-i)= -real i := by simp [real,val,neg_div]

@[simp] theorem real_zero : real 0=0 := by simp [real,val,neg_div]
@[simp] theorem real_one : real (scale prec)=1 := div_self (pos prec).ne'

theorem en (lo : real a.1 ≤ x) (hi : x ≤ real a.2) : In a x :=
  ⟨(div_le_iff₀ (pos _)).mp lo,(le_div_iff₀ (pos _)).mp hi⟩

theorem limits (h : In a x) : real a.1 ≤ x ∧ x ≤ real a.2 := ends h

theorem neg_mem (h : In a x) : In (neg a) (-x) := by
  apply en <;> simp only [neg,real_neg,neg_le_neg_iff] <;> exact (by first | exact (limits h).1 | exact (limits h).2)

theorem abs_mem (h : In a x) : |x| ≤ real (mag a) := by
  have l := real_mono (le_max_left (-a.1) a.2)
  rw [real_neg] at l
  unfold mag
  exact abs_le.mpr ⟨by linarith [(limits h).1],(limits h).2.trans (real_mono (le_max_right _ _))⟩

theorem sym_mem {z : ℤ} (h : |x| ≤ real z) : In (sym z) x :=
  en (by simpa [sym,real_neg] using (abs_le.mp h).1) (abs_le.mp h).2

theorem inv_mem (h : In a x) (hp : 0 < a.1) : In (invI a) x⁻¹ := by
  obtain ⟨l,u⟩ := limits h
  have xp := (real_pos hp).trans_le l
  have hp' : 0 < a.2 := by
    have k : (a.1:ℝ) ≤ a.2 := h.1.trans h.2
    exact hp.trans_le (by exact_mod_cast k)
  have eq (z : ℤ) (hz : 0 < z) :
      (((scale prec:ℤ)^2:ℤ):ℝ)/z.toNat/scale prec = (real z)⁻¹ := by
    unfold real val
    rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hz.le]
    push_cast
    have := pos prec
    have : (0:ℝ) < z := by exact_mod_cast hz
    field_simp
    ring
  have f := rounding prec false ((scale prec:ℤ)^2) a.2.toNat
  have g := rounding prec true ((scale prec:ℤ)^2) a.1.toNat
  rw [eq _ hp'] at f
  rw [eq _ hp] at g
  apply en
  · apply le_trans f
    simpa using one_div_le_one_div_of_le xp u
  · apply le_trans _ g
    simpa using one_div_le_one_div_of_le (real_pos hp) l

theorem root_mem (h : In a x) (ok : rootOk a = true) :
    In (sqrtI a) (Real.sqrt x) ∧ 0 < (sqrtI a).1 := by
  rw [rootOk,decide_eq_true_eq] at ok
  obtain ⟨l,lo,_,hi,r⟩ := ok
  have f : ((sqrtI a).1:ℝ)^2 ≤ a.1 * (scale prec:ℝ) := by exact_mod_cast lo
  have g : (a.2:ℝ)*scale prec ≤ ((sqrtI a).2:ℝ)^2 := by exact_mod_cast hi
  have p := pos prec
  have e := mul_le_mul_of_nonneg_right h.1 p.le
  have u := mul_le_mul_of_nonneg_right h.2 p.le
  have lp : (real (sqrtI a).1)^2 ≤ x := by
    rw [real,val,div_pow,div_le_iff₀ (by positivity)]
    linarith
  have rp : x ≤ (real (sqrtI a).2)^2 := by
    rw [real,val,div_pow,le_div_iff₀ (by positivity)]
    linarith
  exact ⟨en (Real.le_sqrt (real_pos l).le (by linarith [sq_nonneg (real (sqrtI a).1)]) |>.mpr lp)
    (Real.sqrt_le_iff.mpr ⟨(real_pos r).le,rp⟩),l⟩

theorem theta_mem (h : In a x) (k : 100*mag a ≤ scale prec) :
    In (range 49 51 100) (XorTail.theta x) := by
  have hp := pos prec
  have k' : 100*(mag a:ℝ) ≤ scale prec := by exact_mod_cast k
  have l : |x| ≤ 1/100 := by
    refine (abs_mem h).trans ?_
    rw [real,val,div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 100)]
    linarith
  apply enclose
  norm_num
  exact XorTail.theta_mem l

end
end GeneralizedIntervalArithmetic.XorBridge
