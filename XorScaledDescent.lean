import XorResponse

namespace GeneralizedIntervalArithmetic.XorScaledDescent
open XorDrift XorRows XorMargins XorRowChange XorForcing XorScaled XorTightRate XorCorrection
open XorOrbit (exact_run)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open Real (log)
open Filter Topology
noncomputable section

private theorem relative : Lim (fun n => D rate n / rate n) 0 := by
  have h := ((((vl.div_atTop vt).mul nextV).add relativeV).mul ell_next).sub
    ((slow.div_atTop vt).div_atTop ellTop)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [ellTop.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    vt.eventually (eventually_gt_atTop 0)] with n hn he hv
  change 0 < ell (n+1) at hn
  simp only [D,rate,W,V]
  field_simp
  ring

private theorem next_excess :
    Lim (fun n => scale n * excess (n+1)) (147328/81) := by
  have h := (tracked.comp (tendsto_add_atTop_nat 1)).div
    ((nextV.pow 2).mul ell_next) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [ellTop.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    Vt.eventually (eventually_gt_atTop 0),
    (Vt.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)] with n hn he hv hw
  change 0 < ell (n+1) at hn
  change 0 < V (n+1) at hw
  simp only [Pi.div_apply,Function.comp_apply,scale,Z]
  field_simp
  ring

/-- If h = tL − 33/2, track Vh minus the smooth approximation g to
V(Dh+h). The terms from changing V and changing g contribute equally. -/
theorem difference : Lim (fun n => rate n*(V n*D excess n)) (-8*(147328/81)) := by
  obtain ⟨g,_,he,hg⟩ := XorResponse.batch
  have cross : Lim (fun n => rate n*(D V n*excess (n+1))) (4*(147328/81)) := by
    refine (dV.mul next_excess).congr' ?_
    filter_upwards [ltTop.eventually (eventually_gt_atTop 0),
      vt.eventually (eventually_gt_atTop 0)] with n he hv
    unfold rate W scale Z
    simp only [V]
    field_simp
    ring
  let q := fun n => V n*excess n-g n
  have lag : Lim (fun n => rate n*q n) (8*(147328/81)) := by
    apply track_scaled (XorResponse.rate_top.eventually (eventually_gt_atTop 0)) relative
    refine adjust ((he.add cross).sub hg) (by ring) fun n => ?_
    simp only [D,q]
    ring
  exact adjust (he.sub lag) (by ring) fun n => by unfold q; ring

private theorem eq (n : ℕ) : excess n = time n * L (model n) - 33/2 := by
  rw [← exact_run,XorOrbit.State.batch]
  unfold excess m x y z
  ring

private theorem next_loss : Lim (fun n => rate n*(V n*L (model (n+1)))) 0 := by
  have h : Lim (fun n : ℕ => time n / (↑(n+1:ℕ) : ℝ)) 1 := by
    have t : Tendsto (fun n : ℕ => (↑(n+1:ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine adjust (((const 189999).div_atTop t).add_const 1) (by norm_num) fun n => ?_
    unfold time
    push_cast
    field_simp
    ring
  have k := (XorLimit.scaled_loss.comp (tendsto_add_atTop_nat 1))
  refine adjust ((((poly 5).div_atTop ltTop).mul h).mul k) (by ring) fun n => ?_
  simp only [Function.comp_apply,rate,W,V]
  rw [mul_assoc _ (time n / _),← mul_assoc (time n / _) _ _,div_mul_cancel₀ _ (by positivity),
    div_right_comm,← mul_assoc,div_mul_cancel₀ _ (time_pos n).ne']
  ring

def scaled (n : ℕ) := (n:ℝ)*L (model n)

-- Keep the 190000 shift in both the multiplier and the difference
-- until the exact one-step identity has been applied.
private theorem shift (n : ℕ) :
    (n:ℝ)*(scaled n-scaled (n+1)) =
      -((n:ℝ)/time n)^2 * D excess n - 190000*((n:ℝ)/time n)*L (model (n+1)) := by
  simp only [scaled,D,eq,time]
  push_cast
  field_simp
  ring

/-- The positive leading coefficient of the one-step decrease in nLₙ. -/
theorem decrement :
    Tendsto (fun n : ℕ => (log n)^5 / log (log n) *
      ((n:ℝ)*(scaled n-scaled (n+1)))) atTop (𝓝 (36832/81)) := by
  have r : Lim (fun n : ℕ => (n:ℝ)/time n) 1 := by
    refine adjust ((const 1).sub ((const 190000).div_atTop time_top)) (by norm_num) fun n => ?_
    have := time_pos n
    field_simp
    unfold time
    ring
  have h := ((ratio.pow 5).mul logs_ratio).mul
    ((((r.pow 2).neg).mul difference).sub ((r.const_mul 190000).mul next_loss))
  norm_num at h
  refine h.congr' ?_
  have l : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_gt_atTop 0)] with n hv he hl
  rw [shift]
  have := time_pos n
  simp only [rate,W,V]
  field_simp
  ring

theorem eventually_decreasing : ∀ᶠ n in atTop, scaled (n+1) < scaled n := by
  have l : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [decrement.eventually_const_lt (by norm_num : (0:ℝ)<36832/81),
    l.eventually (eventually_gt_atTop 0),t.eventually (eventually_gt_atTop 0)] with n hn hl ht
  exact sub_pos.mp (pos_of_mul_pos_right
    (pos_of_mul_pos_right hn (div_nonneg (pow_nonneg ht.le _) hl.le)) (Nat.cast_nonneg _))

theorem strict_tail : ∃ N : ℕ, StrictAntiOn scaled (Set.Ici N) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_decreasing
  refine ⟨N,?_⟩
  intro m hm n hn' h
  clear hn'
  change N ≤ m at hm
  induction n,h using Nat.le_induction with
  | base => exact hN m hm
  | succ n hn ih => exact (hN n (hm.trans (Nat.le_of_succ_le hn))).trans ih

end
end GeneralizedIntervalArithmetic.XorScaledDescent
