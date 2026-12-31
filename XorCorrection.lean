import XorForcing

namespace GeneralizedIntervalArithmetic.XorCorrection
open XorOrbit XorDrift XorScaled XorGrowth XorTightRate XorRows XorMargins XorForcing
open SigmoidIteration (model)
open SigmoidXorStep (L)
open SigmoidXorBatch (X)
open Real (log)
open Filter Topology
noncomputable section

def scale (n : ℕ) := Z n / ell n

theorem ell_next : Lim (fun n => ell n / ell (n+1)) 1 := by
  have d : Lim (D ell) 0 := by
    refine (slow.div_atTop vt).congr' ?_
    filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have t : Tendsto (fun n => ell (n+1)) atTop atTop := ltTop.comp (tendsto_add_atTop_nat 1)
  have h := (const 1).sub ((small_step d).div_atTop t)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div,div_self hn.ne',sub_sub_cancel]

private theorem relative : Lim (fun n => D scale n / scale n) 0 := by
  have t : Tendsto (fun n => ell (n+1)) atTop atTop := ltTop.comp (tendsto_add_atTop_nat 1)
  have h := (((relativeV.mul (nextV.add_const 1)).mul ell_next).sub
    ((slow.div_atTop vt).div_atTop t))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    vt.eventually (eventually_gt_atTop 0)] with n hn he hv
  change 0 < ell (n+1) at hn
  simp only [D,scale,Z,V]
  field_simp
  ring

-- Multiplying by a slowly varying scale preserves the tracking limit.
theorem track_scaled {scale f : SeqR} {c : ℝ}
    (pos : ∀ᶠ n in atTop, 0 < scale n)
    (relative : Lim (fun n => D scale n / scale n) 0)
    (b : Lim (fun n => scale n*(D f n+f n)) c) :
    Lim (fun n => scale n*f n) c := by
  have nx : Lim (fun n => scale (n+1)/scale n) 1 := by
    have h := (relative.div_atTop time_top).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [pos] with n hn
    have := time_pos n
    simp only [D]
    field_simp
    ring
  have k := nx.sub relative
  rw [sub_zero] at k
  apply track (w := fun _ => 1) s_top (Eventually.of_forall fun _ => le_rfl)
    (by simpa using logs : Lim (fun n => 1 * D s n) 1) k zero_lt_one
  refine (nx.mul b).congr' ?_
  filter_upwards [pos] with n hn
  simp only [D]
  field_simp
  ring

theorem tracked : Lim (fun n => scale n * excess n) (147328/81) := by
  have pos : ∀ᶠ n in atTop, 0 < scale n := by
    filter_upwards [Zt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0)]
      with n hn he
    exact div_pos hn he
  apply track_scaled pos relative
  refine adjust forcing rfl fun n => ?_
  unfold W scale Z
  ring

theorem ratio : Lim (fun n : ℕ => log n/v n) (1/2) := by
  have t := (XorReadout.relative.inv₀ (by norm_num)).sub (XorParameters.shift.div_atTop vt)
  refine adjust t (by norm_num) fun n => ?_
  change (v n/s n)⁻¹ - _ = _
  rw [inv_div,sub_div,sub_sub_cancel]

theorem logs_ratio : Lim (fun n : ℕ => ell n/log (log n)) 1 := by
  have t : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (XorParameters.shift₂.div_atTop t).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div,div_self hn.ne',sub_add_cancel]
  rfl

private theorem unshift {f a : SeqR} {b c d : ℝ} (h : Lim (fun n => time n*f n) b)
    (small : Lim (fun n => a n/time n) 0)
    (e : Lim (fun n => a n*(time n*f n-c)) d) :
    Lim (fun n : ℕ => a n*((n:ℝ)*f n-c)) d := by
  refine adjust (e.sub ((small.mul h).const_mul 190000)) (by ring) fun n => ?_
  rw [show a n/time n*(time n*f n) = a n*f n by
    rw [← mul_assoc,div_mul_cancel₀ _ (time_pos n).ne']]
  unfold time
  ring

/-- The first nonzero correction for the summed half-squared loss.
The four larger row corrections cancel. -/
theorem next_order :
    Tendsto (fun n : ℕ => (log n)^4 / log (log n) * ((n:ℝ)*L (model n) - 33/2))
      atTop (𝓝 (9208/81)) := by
  have eq (n : ℕ) : time n*L (model n) - 33/2 = excess n := by
    rw [← exact_run,State.batch]
    unfold excess m x y z
    ring
  have h : Lim (fun n => time n*L (model n)) (33/2) := by
    refine adjust ((rx.val.add (ry.val.const_mul 2)).add rz.val) (by norm_num) fun n => ?_
    have e := eq n
    unfold excess at e
    linarith
  have k : Lim (fun n => scale n/time n) 0 := by
    refine adjust ((poly 4).div_atTop ltTop) rfl fun n => ?_
    unfold scale Z V
    ring
  have t := unshift (c := 33/2) h k (d := 147328/81) (by simp only [eq]; exact tracked)
  have q := ((ratio.pow 4).mul logs_ratio).mul t
  norm_num at q
  refine q.congr' ?_
  have l : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_gt_atTop 0)] with n hv he hl
  unfold scale Z V
  rw [div_pow]
  field_simp
  ring

private theorem individual {p f : SeqR} {a b : ℝ} (e : ∀ n, time n*f n = m p n)
    (h : Jet V (m p) a b) : Lim (fun n : ℕ => (log n)^2 * ((n:ℝ)*f n-a)) (b/4) := by
  have t := unshift (f := f) (a := V) (c := a) (b := a) (d := b)
    (by simp only [e]; exact h.base) (poly 2) (by simp only [e]; exact h.term)
  have q := (ratio.pow 2).mul t
  rw [show ((1:ℝ)/2) ^ 2 * b = b/4 by ring] at q
  refine q.congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hv
  unfold V
  field_simp
  ring

def correction : Fin 4 → ℝ := ![20/9,-4/9,-4/9,-4/3]

theorem row (i : Fin 4) :
    Tendsto (fun n : ℕ => (log n)^2 * ((n:ℝ)*SigmoidBackprop.loss (X i) (SigmoidXorBatch.Y i) (model n)
      - XorLimit.share i)) atTop (𝓝 (correction i)) := by
  have h (p : SeqR) (a b : ℝ) (q : Jet V (m p) a b) (j : Fin 4)
      (e : ∀ n, time n*SigmoidBackprop.loss (X j) (SigmoidXorBatch.Y j) (model n) = m p n)
      (ha : XorLimit.share j = a) (hb : correction j = b/4) :
      Lim (fun n : ℕ => (log n)^2 * ((n:ℝ)*SigmoidBackprop.loss (X j) (SigmoidXorBatch.Y j) (model n)
        - XorLimit.share j)) (correction j) := by
    rw [ha,hb]
    exact individual e q
  fin_cases i
  refine h x _ _ (massJet rx settled.1).1 _ ?_ (by norm_num [XorLimit.share]) (by norm_num [correction])
  rotate_left
  refine h y _ _ (massJet ry settled.2.1).1 _ ?_ (by norm_num [XorLimit.share]) (by norm_num [correction])
  rotate_left
  refine h y _ _ (massJet ry settled.2.1).1 _ ?_ (by norm_num [XorLimit.share]) (by norm_num [correction])
  rotate_left
  refine h z _ _ (massJet rz settled.2.2).1 _ ?_ (by norm_num [XorLimit.share]) (by norm_num [correction])
  rotate_left
  all_goals
    intro n
    rw [SigmoidBackprop.loss,← exact_run,(State.row _ _).2]
    norm_num [m,x,y,z,SigmoidXorBatch.Y,SigmoidXorBatch.targets,SigmoidXorBatch.bits,SigmoidXor.target]
    ring

/-- The scaled loss approaches its limit from above eventually. -/
theorem above : ∀ᶠ n : ℕ in atTop, 33/2 < (n:ℝ)*L (model n) := by
  have t : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [next_order.eventually_const_lt (by norm_num : (0:ℝ)<9208/81),
    t.eventually (eventually_gt_atTop 0)] with n hn hp
  exact sub_pos.mp (pos_of_mul_pos_right hn (div_nonneg (by positivity) hp.le))

end
end GeneralizedIntervalArithmetic.XorCorrection
