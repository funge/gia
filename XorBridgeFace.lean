import XorBridgeSlab

namespace GeneralizedIntervalArithmetic.XorBridge.Slab
open XorGrid XorTail.Series
noncomputable section

variable {s : Slab} {t δ : ℝ} {Y : Vec ℝ} {i : Axis} {j : Form}

theorem positive_radius (h : s.face i j = true) (ht : 0 ≤ t) (u : t ≤ real s.len+real s.over) :
    0 ≤ s.radius i t := by
  simp only [face,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : In (0,s.len+s.over) t := closed (by simpa) (by rw [real_add]; exact u)
  exact (real_zero.symm.le.trans (real_mono h.2.1)).trans (limits (rad_mem i e)).1

private def weight (i : Axis) (g : Vec ℝ) (k : Axis) := if i=k then g k else |g k|

private theorem endpoint {a : I} {c b : ℝ} {g : Vec ℝ} {T : ℝ}
    (h : (s.need i j a).2 ≤ s.B i) (ht : In a T)
    (hc : In j.c c) (hb : In j.t b) (hg : ∀ k, In (j.g k) (g k))
    (τ : In (sym s.mid.2) t) (pos : ∀ k, 0 ≤ s.radius k T) :
    |c+b*t-real (s.b i)| + (∑ k, weight i g k*s.radius k T) ≤ real (s.B i) := by
  have l : In (sub (s.deviation j) (pt (s.b i))) (c+b*t-real (s.b i)) := by
    rw [mul_comm b]; exact minus (plus hc (times τ hb)) (exactI _)
  have w : In (sym (mag (sub (s.deviation j) (pt (s.b i))))) |c+b*t-real (s.b i)| :=
    sym_mem (by rw [abs_abs]; exact abs_mem l)
  apply le_trans _ (real_mono h)
  apply (limits (a := s.need i j a) _).2
  refine plus w (summation fun k => ?_)
  by_cases e : i=k
  · simp only [weight,if_pos e]
    exact times (hg k) (rad_mem k ht)
  · simp only [weight,if_neg e]
    have u := (limits (rad_mem (s := s) k ht)).2
    rcases le_total 0 (g k) with m|m
    · rw [abs_of_nonneg m]
      exact times (hg k) (sym_mem (by rw [abs_of_nonneg (pos k)]; exact u))
    · rw [abs_of_nonpos m,neg_mul,← mul_neg]
      exact times (hg k) (sym_mem (by rw [abs_neg,abs_of_nonneg (pos k)]; exact u))

private theorem interpolate {g : Vec ℝ} {d : ℝ}
    (len : 0 < real s.len) (ht : t ∈ Set.Icc (0:ℝ) (real s.len))
    (a : d+(∑ k, g k*s.radius k 0) ≤ real (s.B i))
    (b : d+(∑ k, g k*s.radius k (real s.len)) ≤ real (s.B i)) :
    d+(∑ k, g k*s.radius k t) ≤ real (s.B i) := by
  have e (z : ℝ) : d+(∑ k, g k*s.radius k z) =
      (d+∑ k, g k*real (s.r k))+z*(∑ k, g k*real (s.B k)) := by
    simp only [radius,mul_add,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e] at a b ⊢
  simpa using lerp (d := 0) (c := real (s.B i)) len ht (by simpa using a) (by simpa using b)

private theorem contract {e g r : Vec ℝ} {b z : ℝ}
    (jump : 0 ≤ δ) (sgn : 0 ≤ 1+δ*g i) (hr : ∀ k, |e k| ≤ r k)
    (bound : |z|+(∑ k, weight i g k*r k) ≤ b) :
    |e i+δ*(z+∑ k, g k*e k)| ≤ r i+δ*b := by
  let f (k : Axis) := if i=k then 0 else g k*e k
  let m (k : Axis) := if i=k then 0 else |g k| * r k
  have split : (∑ k, g k*e k) = g i*e i + ∑ k, f k := by
    rw [← show (∑ k : Axis, if i=k then g k*e k else 0) = g i*e i from by simp,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    split <;> simp
  have sep : (∑ k, weight i g k*r k) = g i*r i + ∑ k, m k := by
    rw [← show (∑ k : Axis, if i=k then g k*r k else 0) = g i*r i from by simp,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : i=k <;> simp [m,weight,h]
  have u : |∑ k, f k| ≤ ∑ k, m k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro k _
    by_cases h : i=k
    · simp [f,m,h]
    · simp only [f,m,if_neg h,abs_mul]
      exact mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)
  rw [sep] at bound
  rw [split,show e i+δ*(z+(g i*e i + ∑ k, f k)) =
    (1+δ*g i)*e i+δ*(z+∑ k, f k) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg sgn,abs_of_nonneg jump]
  have h := (abs_add_le z _).trans (add_le_add le_rfl u)
  linarith only [mul_le_mul_of_nonneg_left (hr i) sgn,mul_le_mul_of_nonneg_left h jump,
    mul_le_mul_of_nonneg_left bound jump]

theorem advance_axis {d : ℝ}
    (len : 0 < real s.len) (ht : t ∈ Set.Icc (0:ℝ) (real s.len))
    (jump : δ ∈ Set.Icc (0:ℝ) (real s.over))
    (r : s.region t Y) (good : ∀ k, s.face k (s.res.slope k) = true)
    (e : Represents (s.args t Y) (s.res.slope i) d) :
    |Y i+δ*d-s.alpha i (t+δ)| ≤ s.radius i (t+δ) := by
  have h := good i
  simp only [face,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,c,b,g,hc,hb,hg,q⟩ := e h.1
  have ov : 0 ≤ real s.over := jump.1.trans jump.2
  have both := h.2.2.2
  have a := endpoint both.1 iz hc hb hg (shift_mem ht)
    (fun k => positive_radius (good k) le_rfl (by linarith))
  have b' := endpoint both.2 (exactI _) hc hb hg (shift_mem ht)
    (fun k => positive_radius (good k) len.le (by linarith))
  have need := interpolate len ht a b'
  have u : In (0,s.over) δ := closed (by simpa using jump.1) jump.2
  have l := (limits (plus (one prec) (times u (hg i)))).1
  have sign : 0 ≤ 1+δ*g i := (real_zero.symm.le.trans (real_mono h.2.2.1)).trans l
  have z := contract (e := (s.args t Y).e) jump.1 sign r need
  rw [q]
  change |Y i+δ*(c+b*(t-real s.len/2)+_)-_| ≤ _
  simp only [args,alpha,radius] at z ⊢
  convert z using 1
  · congr 1
    ring
  · ring

end
end GeneralizedIntervalArithmetic.XorBridge.Slab
