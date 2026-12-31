import XorReadout

namespace GeneralizedIntervalArithmetic.XorHidden
open XorOrbit XorScaled XorGrowth XorTightRate XorReadout
open LogisticModelInference (sigmoid sigmoid_range)
open Real (exp exp_pos log)
open Filter Topology
noncomputable section

def E (n : ℕ) := exp (orbit n).b
def F (n : ℕ) := exp ((orbit n).w - (orbit n).b)
def db (n : ℕ) := (orbit n).db
def du (n : ℕ) := (orbit n).dw - db n

private theorem active : Tendsto (fun n => (orbit n).a) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (divide tendsto_id (u := fun n => 1-(orbit n).a) miss)

private theorem inactive : Tendsto (fun n => (orbit n).f) atTop (𝓝 0) :=
  divide tendsto_id leak

private theorem far : Tendsto (fun n => (orbit n).g) atTop (𝓝 0) :=
  divide tendsto_id last_small

private theorem tiny : Tendsto db atTop (𝓝 0) ∧ Tendsto du atTop (𝓝 0) := by
  have one := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have h : Tendsto (fun i => (orbit i).H) atTop (𝓝 0) := by
    have k := miss.mul active
    rw [zero_mul] at k
    exact k.congr' (Eventually.of_forall fun i => mul_right_comm _ _ _)
  have i : Tendsto (fun n => (orbit n).I) atTop (𝓝 0) := by
    simpa [State.I] using leak.mul (one.sub inactive)
  have j : Tendsto (fun n => (orbit n).J) atTop (𝓝 0) := by
    simpa [State.J] using last_small.mul (one.sub far)
  have unscale {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto (fun n => time n*f n) atTop (𝓝 c)) :
      Tendsto f atTop (𝓝 0) :=
    (hf.div_atTop time_top).congr' (Eventually.of_forall fun n =>
      mul_div_cancel_left₀ _ (time_pos n).ne')
  have a := h.mul (unscale first.2)
  have b := i.mul (unscale mixed.2)
  have c := j.mul (unscale last.2)
  have k : Tendsto db atTop (𝓝 0) := by
    unfold db
    simpa [db,State.db,mul_assoc] using (a.sub (b.const_mul 2)).add c
  exact ⟨k,by simpa [du,State.dw] using (b.sub c).sub k⟩

-- The three weighted gradient terms, normalized by the change in log² time.
def K (n : ℕ) := E n * (orbit n).H * (orbit n).A / tick n
def M (n : ℕ) := F n * (orbit n).I * (orbit n).B / tick n
def N (n : ℕ) := F n * (orbit n).J * (orbit n).C / tick n

private theorem odds (x : ℝ) : exp x * (1-sigmoid x) = sigmoid x := by
  unfold sigmoid
  have := exp_pos x
  field_simp

private theorem reciprocal (x : ℝ) : exp (-x) * sigmoid x = 1 - sigmoid x := by
  rw [Real.exp_neg,inv_mul_eq_div,div_eq_iff (exp_pos _).ne',mul_comm (1-sigmoid x),odds]

private theorem attenuation : Tendsto (fun n => exp (-(orbit n).w)) atTop (𝓝 0) := by
  have one := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have h := (inactive.div (one.sub inactive) (by norm_num)).mul
    ((one.sub active).div active one_ne_zero)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let p := orbit n
  change p.f / (1-p.f) * ((1-p.a)/p.a) = exp (-p.w)
  rw [show -p.w = (p.b-p.w) + -p.b by ring, Real.exp_add]
  congr 1
  · exact (div_eq_iff (sub_pos.mpr (sigmoid_range _).2).ne').mpr (odds _).symm
  · exact (div_eq_iff (sigmoid_range _).1.ne').mpr (reciprocal _).symm

private theorem common : Tendsto (fun n => (orbit n).v / (time n * tick n)) atTop (𝓝 1) := by
  have h := relative.div clock (by norm_num)
  norm_num at h
  exact h.congr' (Eventually.of_forall fun n => div_div_div_cancel_right₀ (s_pos n).ne' _ _)

theorem coefficients :
    Tendsto K atTop (𝓝 2) ∧ Tendsto M atTop (𝓝 (9/2)) ∧ Tendsto N atTop (𝓝 0) := by
  have one := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have k := (common.mul (active.pow 2)).mul first.2
  have m := (common.mul ((one.sub inactive).pow 2)).mul mixed.2
  have z := ((common.mul attenuation).mul ((one.sub far).pow 2)).mul last.2
  norm_num at k m z
  refine ⟨k.congr' (Eventually.of_forall fun n => ?_),
    m.congr' (Eventually.of_forall fun n => ?_),z.congr' (Eventually.of_forall fun n => ?_)⟩
  · have e : E n * (1-(orbit n).a) = (orbit n).a := odds _
    unfold K State.H
    have := time_pos n
    have := tick_pos n
    field_simp
    linear_combination time n * tick n * (orbit n).v * (orbit n).a * (orbit n).A * (-e)
  · have e : F n * (orbit n).f = 1-(orbit n).f := by
      unfold F State.f
      rw [← neg_sub,reciprocal]
    unfold M State.I
    have := time_pos n
    have := tick_pos n
    field_simp
    linear_combination time n * tick n * (orbit n).v * (1-(orbit n).f) * (orbit n).B * (-e)
  · have e : F n * (orbit n).g = exp (-(orbit n).w) * (1-(orbit n).g) := by
      unfold F State.g
      rw [← reciprocal,← mul_assoc,← Real.exp_add]
      ring_nf
    unfold N State.J
    have := time_pos n
    have := tick_pos n
    field_simp
    linear_combination time n * tick n * (orbit n).v * (1-(orbit n).g) * (orbit n).C * (-e)

-- Exact exponential difference quotient, including stationary steps.
private def phi (x : ℝ) := if x = 0 then 1 else (exp x - 1)/x

private theorem phi_mul (x : ℝ) : phi x * x = exp x - 1 := by
  by_cases h : x = 0
  · simp [h]
  · simp [phi,h]

private theorem phi_limit {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => phi (u n)) atTop (𝓝 1) := by
  have e : ∀ᶠ n in atTop, |phi (u n) - 1| ≤ |u n| := by
    filter_upwards [h.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)] with n hn
    by_cases hz : u n = 0
    · simp [hz,phi]
    rw [← mul_le_mul_iff_of_pos_right (abs_pos.mpr hz),← abs_mul,sub_mul,phi_mul,one_mul,
      ← sq,sq_abs]
    exact Real.abs_exp_sub_one_sub_id_le hn.le
  have k : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using h.abs

  have l := (tendsto_const_nhds (x := (1:ℝ))).sub k
  have r := (tendsto_const_nhds (x := (1:ℝ))).add k
  rw [sub_zero] at l
  rw [add_zero] at r
  refine l.squeeze' r ?_ ?_ <;> filter_upwards [e] with n he <;> linarith [abs_le.mp he]

-- The exponential corrections move both ratios to the next iterate.
private def a (n : ℕ) := phi (db n) * K n
private def b (n : ℕ) := phi (db n) * (2*M n-N n) * (exp (du n)/exp (db n))
private def c (n : ℕ) := phi (du n) * (3*M n-2*N n)
private def d (n : ℕ) := phi (du n) * K n * (exp (db n)/exp (du n))

private theorem limits : Tendsto a atTop (𝓝 2) ∧ Tendsto b atTop (𝓝 9) ∧
    Tendsto c atTop (𝓝 (27/2)) ∧ Tendsto d atTop (𝓝 2) := by
  obtain ⟨k,m,z⟩ := coefficients
  obtain ⟨h,g⟩ := tiny
  have p := phi_limit h
  have q := phi_limit g
  have u := (Real.continuous_exp.tendsto _).comp h
  have v := (Real.continuous_exp.tendsto _).comp g
  refine ⟨?_,?_,?_,?_⟩
  · simpa using p.mul k
  · have l := (p.mul ((m.const_mul 2).sub z)).mul (v.div u (exp_pos _).ne')
    norm_num at l
    exact l
  · have l := q.mul ((m.const_mul 3).sub (z.const_mul 2))
    norm_num at l
    exact l
  · simpa using (q.mul k).mul (u.div v (exp_pos _).ne')

private theorem stepE (n : ℕ) : E (n+1) = E n * exp (db n) := by
  unfold E
  rw [← Real.exp_add (orbit n).b (db n)]
  rfl

private theorem stepF (n : ℕ) : F (n+1) = F n * exp (du n) := by
  unfold F du db
  rw [← Real.exp_add,orbit]
  simp only [State.next]
  ring_nf

private theorem slopeE (n : ℕ) : slope E n = a n - b n * (E (n+1)/F (n+1)) := by
  have h : E (n+1) - E n = E n * (phi (db n)*db n) := by
    rw [stepE,phi_mul]; ring
  have h' : exp (du n)/exp (db n)*(E (n+1)/F (n+1)) = E n/F n := by
    rw [stepE,stepF]
    have : 0 < F n := exp_pos _
    field_simp
    ring
  unfold XorGrowth.slope a b
  rw [h,mul_assoc _ (exp (du n)/exp (db n)),h']
  unfold K M N db State.db
  have : 0 < F n := exp_pos _
  have := tick_pos n
  field_simp
  ring

private theorem slopeF (n : ℕ) : slope F n = c n - d n * (F (n+1)/E (n+1)) := by
  have h : F (n+1) - F n = F n * (phi (du n)*du n) := by
    rw [stepF,phi_mul]; ring
  have h' : exp (db n)/exp (du n)*(F (n+1)/E (n+1)) = F n/E n := by
    rw [stepE,stepF]
    have : 0 < E n := exp_pos _
    field_simp
    ring
  unfold XorGrowth.slope c d
  rw [h,mul_assoc _ (exp (db n)/exp (du n)),h']
  unfold K M N du db State.db State.dw
  have : 0 < E n := exp_pos _
  have := tick_pos n
  field_simp
  ring

theorem ratio : Tendsto (fun n => E n/F n) atTop (𝓝 (8/45)) := by
  obtain ⟨ha,hb,hc,hd⟩ := limits
  have h := coupled (E := E) (F := F) (fun n => exp_pos _) (fun n => exp_pos _)
    ha hb hc hd (by norm_num) (by norm_num) (by norm_num) slopeE slopeF
  norm_num at h
  exact h

theorem bias_scale : Tendsto (fun n => E n/scale n) atTop (𝓝 (2/5)) := by
  apply from_slope
  have h := limits.1.sub (limits.2.1.mul (ratio.comp (tendsto_add_atTop_nat 1)))
  norm_num at h
  exact h.congr' (Eventually.of_forall fun n => (slopeE n).symm)

theorem bias : Tendsto (fun n => (orbit n).b - 2*log (s n)) atTop (𝓝 (log (2/5))) := by
  refine (bias_scale.log (by norm_num)).congr' (Eventually.of_forall fun n => ?_)
  unfold E scale
  rw [Real.log_div (exp_pos _).ne' (pow_pos (s_pos n) _).ne',Real.log_exp,Real.log_pow]
  norm_num

theorem weight : Tendsto (fun n => (orbit n).w - 4*log (s n)) atTop (𝓝 (log (9/10))) := by
  have h := (bias_scale.pow 2).div ratio (by norm_num)
  norm_num at h
  refine (h.log (by norm_num)).congr' (Eventually.of_forall fun n => ?_)
  have he : 0 < E n := exp_pos _
  have hf : 0 < F n := exp_pos _
  have hs : 0 < scale n := pow_pos (s_pos n) _
  simp only [Pi.div_apply]
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_div he.ne' hs.ne',Real.log_div he.ne' hf.ne',E,F,scale,Real.log_pow,
    Real.log_exp,Real.log_exp]
  push_cast
  ring

end
end GeneralizedIntervalArithmetic.XorHidden
