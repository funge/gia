import XorScaled

namespace GeneralizedIntervalArithmetic.XorGrowth
open XorTightRate XorScaled
open Real (log)
open Filter Topology
noncomputable section

def s (n : ℕ) := log (time n)
def scale (n : ℕ) := s n ^ 2
def tick (n : ℕ) := scale (n+1) - scale n
def slope (f : ℕ → ℝ) (n : ℕ) := (f (n+1) - f n) / tick n

theorem s_pos (n : ℕ) : 0 < s n := Real.log_pos (by
  unfold time
  linarith [Nat.cast_nonneg (α := ℝ) n])

theorem s_top : Tendsto s atTop atTop := Real.tendsto_log_atTop.comp time_top

theorem tick_pos (n : ℕ) : 0 < tick n := by
  have h : s n < s (n+1) := Real.log_lt_log (time_pos n) (by unfold time; push_cast; linarith)
  unfold tick scale
  nlinarith [s_pos n]

theorem clock : Tendsto (fun n => time n * tick n / s n) atTop (𝓝 2) := by
  have h : Tendsto (fun n => time n * (s (n+1)-s n)) atTop (𝓝 1) := by
    have k := speed.const_mul 2
    norm_num at k
    refine k.congr' (Eventually.of_forall fun n => ?_)
    unfold target s
    rw [Real.log_div (time_pos _).ne' (by norm_num), Real.log_div (time_pos _).ne' (by norm_num)]
    ring
  have d : Tendsto (fun n => s (n+1)-s n) atTop (𝓝 0) :=
    (h.div_atTop time_top).congr' (Eventually.of_forall fun n =>
      mul_div_cancel_left₀ _ (time_pos n).ne')
  have k := h.mul ((d.div_atTop s_top).add_const 2)
  norm_num at k
  refine k.congr' (Eventually.of_forall fun n => ?_)
  unfold tick scale
  have := s_pos n
  field_simp
  ring

-- A negative upper bound on the slope whenever the *next* point is
-- nonnegative both forces entry below zero and prevents a recrossing.
theorem reject {f B : ℕ → ℝ} {c : ℝ} (h : Tendsto B atTop (𝓝 c)) (hc : c < 0)
    (step : ∀ᶠ n in atTop, 0 ≤ f (n+1) → slope f n ≤ B n) :
    ∀ᶠ n in atTop, f n < 0 := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step.and (h.eventually_lt_const hd))
  have drop (n : ℕ) (hn : N ≤ n) (hf : 0 ≤ f (n+1)) :
      f (n+1)-f n < d*tick n :=
    (div_lt_iff₀ (tick_pos n)).mp (((hN n hn).1 hf).trans_lt (hN n hn).2)
  have entry : ∃ k ≥ N, f k < 0 := by
    by_contra! bad
    have dec (n : ℕ) (hn : N ≤ n) : f n - d*scale n ≤ f N - d*scale N := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have e := drop n hn (bad _ (Nat.le_succ_of_le hn))
        unfold tick at e
        linarith
    have top : Tendsto scale atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp s_top
    obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and
      ((top.const_mul_atTop (neg_pos.mpr hd')).eventually (eventually_gt_atTop
        (f N - d*scale N)))).exists
    linarith only [hg,dec n hn,bad n hn]
  obtain ⟨k,hk,hf⟩ := entry
  refine eventually_atTop.mpr ⟨k,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hf
  | succ n hn ih =>
    apply lt_of_not_ge; intro bad
    linarith only [bad,ih,drop n (hk.trans hn) bad,mul_neg_of_neg_of_pos hd' (tick_pos n)]

theorem from_slope {f : ℕ → ℝ} {c : ℝ} (h : Tendsto (slope f) atTop (𝓝 c)) :
    Tendsto (fun n => f n / scale n) atTop (𝓝 c) := by
  have pos (n : ℕ) : 0 < scale n := pow_pos (s_pos n) _
  apply tendsto_order.2
  constructor
  · intro k hk
    have e := reject (f := fun n => k*scale n - f n)
      ((tendsto_const_nhds (x := k)).sub h) (sub_neg.mpr hk) (by
        filter_upwards with n _
        apply le_of_eq
        unfold slope
        rw [show k*scale (n+1)-f (n+1)-(k*scale n-f n) =
          k*tick n-(f (n+1)-f n) by unfold tick; ring,sub_div,mul_div_cancel_right₀ _ (tick_pos n).ne'])
    filter_upwards [e] with n hn
    exact (lt_div_iff₀ (pos n)).mpr (sub_neg.mp hn)
  · intro k hk
    have e := reject (f := fun n => f n - k*scale n)
      (h.sub_const k) (sub_neg.mpr hk) (by
        filter_upwards with n _
        apply le_of_eq
        unfold slope
        rw [show f (n+1)-k*scale (n+1)-(f n-k*scale n) =
          f (n+1)-f n-k*tick n by unfold tick; ring,sub_div,mul_div_cancel_right₀ _ (tick_pos n).ne'])
    filter_upwards [e] with n hn
    exact (div_lt_iff₀ (pos n)).mpr (sub_neg.mp hn)

-- Express the two slopes in terms of the ratio at the next iterate.
-- At E' = k F' the slope of E-kF is a+d-k(b+c). On either side,
-- positivity of the cross terms makes the drift point inward.
theorem coupled {E F a b c d : ℕ → ℝ} (he : ∀ n, 0 < E n) (hf : ∀ n, 0 < F n)
    {A B C D : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D))
    (bp : 0 < B) (dp : 0 < D) (bc : 0 < B+C)
    (se : ∀ n, slope E n = a n - b n * (E (n+1)/F (n+1)))
    (sf : ∀ n, slope F n = c n - d n * (F (n+1)/E (n+1))) :
    Tendsto (fun n => E n/F n) atTop (𝓝 ((A+D)/(B+C))) := by
  have pos := (hb.eventually_const_lt bp).and (hd.eventually_const_lt dp)
  apply tendsto_order.2
  constructor
  · intro k hk
    have e := reject (f := fun n => k*F n-E n)
      (((hb.add hc).const_mul k).sub (ha.add hd)) (sub_neg.mpr ((lt_div_iff₀ bc).mp hk)) (by
        filter_upwards [pos] with n hn h
        have l := sub_nonneg.mp h
        have u := (div_le_iff₀ (hf _)).mpr l
        have v : 1 ≤ k * (F (n+1)/E (n+1)) := by
          rw [← mul_div_assoc,le_div_iff₀ (he _),one_mul]; exact l
        rw [show slope (fun i => k*F i-E i) n = k*slope F n-slope E n by unfold slope; ring,
          se,sf]
        linarith only [mul_le_mul_of_nonneg_left u hn.1.le,mul_le_mul_of_nonneg_left v hn.2.le])
    filter_upwards [e] with n hn
    exact (lt_div_iff₀ (hf n)).mpr (sub_neg.mp hn)
  · intro k hk
    have e := reject (f := fun n => E n-k*F n)
      ((ha.add hd).sub ((hb.add hc).const_mul k)) (sub_neg.mpr ((div_lt_iff₀ bc).mp hk)) (by
        filter_upwards [pos] with n hn h
        have l := sub_nonneg.mp h
        have u := (le_div_iff₀ (hf _)).mpr l
        have v : k * (F (n+1)/E (n+1)) ≤ 1 := by
          rw [← mul_div_assoc,div_le_iff₀ (he _),one_mul]; exact l
        rw [show slope (fun i => E i-k*F i) n = slope E n-k*slope F n by unfold slope; ring,
          se,sf]
        linarith only [mul_le_mul_of_nonneg_left u hn.1.le,mul_le_mul_of_nonneg_left v hn.2.le])
    filter_upwards [e] with n hn
    exact (div_lt_iff₀ (hf n)).mpr (sub_neg.mp hn)

end
end GeneralizedIntervalArithmetic.XorGrowth
