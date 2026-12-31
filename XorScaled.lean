import XorTightRate
import XorBalance

namespace GeneralizedIntervalArithmetic.XorScaled
open XorOrbit XorBalance XorTightRate
open SigmoidXorStep (L)
open XorDescent (sizeSq)
open Real (exp exp_pos)
open Filter Topology
noncomputable section

def profile (n : ℕ) : Profile :=
  let p := orbit n
  ![p.x-target n, p.y-target n, p.z-target n, p.v*(1-p.a), p.v*p.f]

def energy (n : ℕ) :=
  time n * L (orbit n).point + (orbit n).gap (target n)

/-- Upper bound for t times the change of the energy in one discrete step. -/
def bound (n : ℕ) :=
  let p := orbit n
  let t := time n
  t * L p.point - (2 - 3/2 * (L p.point * sizeSq p.point)) *
    normSq (t*p.dv) (t*p.dc) (t*p.dd) (t*p.db) (t*p.dw) +
    (4*(t*p.dv) + 3*(t*p.dc) + 4*(t*p.dd) - 33*(t*(target (n+1)-target n)))

theorem step (n : ℕ) (hn : 100000 ≤ n) :
    time n * (energy (n+1)-energy n) ≤ bound n := by
  have safe := XorConvergence.invariant n hn
  have less := XorConvergence.descent n
  rw [← exact_run] at safe
  rw [← exact_run,← exact_run,orbit] at less
  have h := XorDescent.decrease_sq _ safe
  rw [← State.update] at h
  have ht := time_pos n
  have e : time (n+1) = time n + 1 := by unfold time; push_cast; ring
  simp only [energy,bound,orbit,e]
  generalize orbit n = p at *
  have u : L p.next.point ≤ L p.point - (2 - 3/2 * L p.point * sizeSq p.point) *
      normSq p.dv p.dc p.dd p.db p.dw := by
    refine h.trans (le_of_eq ?_)
    simp only [State.next,State.point,Function.const,normSq,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
    ring
  have g : p.next.gap (target (n+1)) - p.gap (target n) =
      4*p.dv+3*p.dc+4*p.dd-33*(target (n+1)-target n) := by
    unfold State.gap State.next
    ring
  unfold normSq at u ⊢
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (time n)),
    mul_lt_mul_of_pos_left less ht,congrArg (fun x => time n*x) g]

private theorem box (n : ℕ) (hn : 100000 ≤ n) :
    profile n ∈ Set.Icc (fun _ => 0) (fun _ => 7000) ∧
    0 ≤ energy n ∧ sizeSq (orbit n).point ≤ 100 + 33*(target n + 7000)^2 := by
  obtain ⟨a,b,c⟩ := caps n hn
  have h := tracks n hn
  have s := State.stable n hn
  obtain ⟨d,k,v,hp,hu⟩ := State.offsets s h
  have hs := bounded n hn
  have ht := time_pos n
  unfold State.potential State.distSq at hs
  simp only [energy,profile]
  generalize orbit n = p at *
  generalize target n = m at *
  have u : p.v-4*m ≤ 7000 := by
    nlinarith only [hs,hp,sq_nonneg (p.c-3*m),sq_nonneg (p.d-2*m)]
  have ha : 0 ≤ p.v*(1-p.a) :=
    mul_nonneg s.vpos.le (sub_nonneg.mpr (LogisticModelInference.sigmoid_range _).2.le)
  have hf : 0 ≤ p.v*p.f := mul_nonneg s.vpos.le (LogisticModelInference.sigmoid_range _).1.le
  obtain ⟨hm,x,y,z⟩ := h
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith only [x,y,z,ha,hf]
  · unfold State.penalty at hu
    intro i
    fin_cases i <;> simp <;> linarith only [a,b,c,ha,hf,hu,u]
  · unfold State.gap
    linarith only [d,k,v,mul_pos ht (XorDescent.positive p.point)]
  · simp [sizeSq,State.point,Function.const]
    have h₁ := pow_le_pow_left₀ s.vpos.le (show p.v ≤ 4*(m+7000) by linarith) 2
    have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ p.c) (show p.c ≤ 3*(m+7000) by linarith) 2
    have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ p.d) (show p.d ≤ 2*(m+7000) by linarith) 2
    linarith only [h₁,h₂,h₃]

theorem lower (n : ℕ) (hn : 100000 ≤ n) : 0 ≤ energy n := (box n hn).2.1

theorem extract {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∃ r : Profile, 0 ≤ r 3 ∧ 0 ≤ r 4 ∧
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (fun i => profile (s (φ i))) atTop (𝓝 r) := by
  have h : ∀ᶠ i in atTop, profile (s i) ∈ Set.Icc (fun _ => 0) (fun _ => 7000) := by
    filter_upwards [hs.eventually (eventually_ge_atTop 100000)] with i hi
    exact (box _ hi).1
  obtain ⟨r,hr,φ,hφ,k⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨r,hr.1 3,hr.1 4,φ,hφ.tendsto_atTop,k⟩

theorem time_top : Tendsto time atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem target_top : Tendsto target atTop atTop :=
  (Real.tendsto_log_atTop.comp (time_top.atTop_div_const (by norm_num : (0:ℝ) < 400))).atTop_div_const
    (by norm_num : (0:ℝ) < 2)

private theorem speed :
    Tendsto (fun n => time n * (target (n+1)-target n)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n => (1:ℝ)/2 - (1/2)/time n) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2) (f := atTop (α := ℕ))).sub
      ((tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop time_top)
  refine h.squeeze' tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => (motion n).2.1)
  have l := log_step n (n+1)
  rw [show time (n+1) = time n + 1 by unfold time; push_cast; ring] at l
  have u := (motion n).2.1
  have k : target (n+1)-target n ≤ (1/2)/time n := by
    rw [le_div_iff₀ (time_pos n),mul_comm]; exact u
  linarith only [l,k]

-- The finite-step curvature correction disappears in the limit.
private theorem curvature :
    Tendsto (fun n => L (orbit n).point * sizeSq (orbit n).point) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun n => target n ^ k / time n) atTop (𝓝 0) := by
    have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp target_top
    have e := (Real.tendsto_exp_atTop.comp target_top).inv_tendsto_atTop
    have u := (t.mul e).div_const 400
    simp only [Function.comp_def,Real.exp_neg,zero_mul,zero_div] at u
    refine u.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.inv_apply]
    rw [normalize n]
    have := exp_pos (target n)
    field_simp
    left; ring
  have lim : Tendsto (fun n => 50/time n * (100+33*(target n+7000)^2)) atTop (𝓝 0) := by
    have k := (((h 2).add ((h 1).const_mul 14000)).const_mul 1650).add
      ((h 0).const_mul (50*(100+33*7000^2)))
    simp only [mul_zero,zero_add] at k
    exact k.congr' (Eventually.of_forall fun n => by ring)
  refine tendsto_const_nhds.squeeze' lim (Eventually.of_forall fun n => ?_) ?_
  · have := XorDescent.positive (orbit n).point
    unfold sizeSq; positivity
  · filter_upwards [eventually_ge_atTop 100000] with n hn
    have h₁ : L (orbit n).point ≤ 50/time n := by
      rw [le_div_iff₀ (time_pos n),mul_comm]; exact upper n hn
    exact mul_le_mul h₁ (box n hn).2.2 (by unfold sizeSq; positivity)
      ((XorDescent.positive _).le.trans h₁)

private theorem readout_top : Tendsto (fun n => (orbit n).v) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (target_top.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop 100000] with n hn
  obtain ⟨d,c,v,_,_⟩ := State.offsets (State.stable n hn) (tracks n hn)
  linarith only [d,c,v]

private theorem last_small : Tendsto (fun n => (orbit n).v * (orbit n).g) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' ((tendsto_const_nhds (x := (25:ℝ))).div_atTop readout_top) ?_ ?_
  · filter_upwards [eventually_ge_atTop 100000] with n hn
    exact mul_nonneg (State.stable n hn).vpos.le (LogisticModelInference.sigmoid_range _).1.le
  · filter_upwards [eventually_ge_atTop 100000] with n hn
    rw [le_div_iff₀ (State.stable n hn).vpos]
    linarith only [(State.mixed (State.small n hn) (State.stable n hn)).2]

-- Along any convergent profile subsequence the scaled half loss and
-- the scaled backpropagation mass have the same limit.
theorem row_limit {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {u : ℕ → ℝ} {x : ℝ} (hx : Tendsto (fun i => u i-target (s i)) atTop (𝓝 x)) :
    Tendsto (fun i => time (s i) * err (u i)^2 / 2) atTop (𝓝 (weight x)) ∧
    Tendsto (fun i => time (s i) * mass (u i)) atTop (𝓝 (weight x)) := by
  have ht := target_top.comp hs
  have he := (Real.tendsto_exp_atTop.comp ht).inv_tendsto_atTop
  have h := (Real.continuous_exp.tendsto x).comp hx
  have d : Tendsto (fun i => (exp (target (s i)))⁻¹ + exp (u i-target (s i)))
      atTop (𝓝 (exp x)) := by simpa only [Function.comp_def,zero_add] using he.add h
  have h₁ : Tendsto (fun i => err (u i)) atTop (𝓝 0) := by
    have t := he.div d (exp_pos x).ne'
    rw [zero_div] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_def,Real.exp_sub,err_formula]
    have := exp_pos (u i)
    have := exp_pos (target (s i))
    field_simp
  have h₂ : Tendsto (fun i => time (s i) * err (u i)^2 / 2) atTop (𝓝 (weight x)) := by
    have t := (tendsto_const_nhds (x := (200:ℝ))).div (d.pow 2) (by positivity)
    refine t.congr' (Eventually.of_forall fun i => ?_)
    simp only [Pi.div_apply]
    rw [Real.exp_sub,normalize,err_formula]
    have := exp_pos (u i)
    have := exp_pos (target (s i))
    field_simp
    ring
  refine ⟨h₂,?_⟩
  have h₃ := h₂.mul ((tendsto_const_nhds (x := (1:ℝ))).sub h₁)
  rw [sub_zero,mul_one] at h₃
  exact h₃.congr' (Eventually.of_forall fun i => by unfold mass; ring)

-- Vanishing relative corrections follow from the divergent readout.
private theorem divide {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto (fun i => (orbit (s i)).v * u i) atTop (𝓝 c)) :
    Tendsto u atTop (𝓝 0) := by
  refine (hu.div_atTop (readout_top.comp hs)).congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 100000)] with i hi
  exact mul_div_cancel_left₀ _ (State.stable _ hi).vpos.ne'

private theorem norm_limit {a b c d e : ℕ → ℝ} {A B C D E : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D))
    (he : Tendsto e atTop (𝓝 E)) :
    Tendsto (fun n => normSq (a n) (b n) (c n) (d n) (e n)) atTop (𝓝 (normSq A B C D E)) :=
  ((((ha.pow 2).add (hb.pow 2)).add ((hc.pow 2).const_mul 2)).add (hd.pow 2)).add
    ((he.pow 2).const_mul 2)

-- Along a convergent subsequence the entire update, multiplied by t,
-- is determined by the five limiting coordinates.
set_option maxHeartbeats 1600000 in
theorem limits {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {r : Profile}
    (h : Tendsto (fun i => profile (s i)) atTop (𝓝 r)) :
    Tendsto (fun i => energy (s i)) atTop (𝓝 (value r)) ∧
    Tendsto (fun i => bound (s i)) atTop (𝓝 (drift r)) := by
  let p := fun i => orbit (s i)
  let t := fun i => time (s i)
  let m := fun i => target (s i)
  have hr := tendsto_pi_nhds.mp h
  obtain ⟨l₀,a⟩ := row_limit hs (u := fun i => (p i).x) (x := r 0) (hr 0)
  obtain ⟨l₁,b⟩ := row_limit hs (u := fun i => (p i).y) (x := r 1) (hr 1)
  obtain ⟨l₂,c⟩ := row_limit hs (u := fun i => (p i).z) (x := r 2) (hr 2)
  have hl : Tendsto (fun i => t i * L (p i).point) atTop
      (𝓝 (weight (r 0) + 2*weight (r 1) + weight (r 2))) := by
    refine ((l₀.add (l₁.const_mul 2)).add l₂).congr' (Eventually.of_forall fun i => ?_)
    dsimp only [t]
    rw [State.batch]
    ring
  have u : Tendsto (fun i => (p i).v*(1-(p i).a)) atTop (𝓝 (r 3)) := hr 3
  have v : Tendsto (fun i => (p i).v*(p i).f) atTop (𝓝 (r 4)) := hr 4
  have w : Tendsto (fun i => (p i).v*(p i).g) atTop (𝓝 0) := last_small.comp hs
  constructor
  · have k := ((((((hr 0).const_mul 4).add ((hr 1).const_mul 18)).add
      ((hr 2).const_mul 11)).add (u.const_mul 4)).add (v.const_mul 18)).sub (w.const_mul 11)
    rw [mul_zero,sub_zero] at k
    refine (hl.add k).congr' (Eventually.of_forall fun i => ?_)
    change t i * L (p i).point + (4*((p i).x-m i)+18*((p i).y-m i)+11*((p i).z-m i)+
      4*((p i).v*(1-(p i).a))+18*((p i).v*(p i).f)-11*((p i).v*(p i).g)) =
      t i * L (p i).point + (p i).gap (m i)
    unfold State.x State.y State.z State.gap
    ring
  · have one := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
    have ha : Tendsto (fun i => (p i).a) atTop (𝓝 1) := by
      simpa using one.sub (divide hs (u := fun i => 1-(p i).a) u)
    have hf := divide hs (u := fun i => (p i).f) v
    have hg := divide hs (u := fun i => (p i).g) w
    have hH : Tendsto (fun i => (p i).H) atTop (𝓝 (r 3)) := by
      have h₁ := u.mul ha
      rw [mul_one] at h₁
      exact h₁.congr' (Eventually.of_forall fun i => mul_right_comm _ _ _)
    have hI : Tendsto (fun i => (p i).I) atTop (𝓝 (r 4)) := by
      simpa [State.I] using v.mul (one.sub hf)
    have hJ : Tendsto (fun i => (p i).J) atTop (𝓝 0) := by
      simpa [State.J] using w.mul (one.sub hg)
    change Tendsto (fun i => t i*(p i).A) atTop _ at a
    change Tendsto (fun i => t i*(p i).B) atTop _ at b
    change Tendsto (fun i => t i*(p i).C) atTop _ at c
    let A := weight (r 0)
    let B := weight (r 1)
    let C := weight (r 2)
    have dv : Tendsto (fun i => t i*(p i).dv) atTop (𝓝 A) := by
      have h₁ := ((ha.mul a).sub ((hf.mul b).const_mul 2)).add (hg.mul c)
      simp only [one_mul,zero_mul,mul_zero,sub_zero,add_zero] at h₁
      exact h₁.congr' (Eventually.of_forall fun i => by unfold State.dv; ring)
    have dc : Tendsto (fun i => t i*(p i).dc) atTop (𝓝 (-A+2*B-C)) :=
      ((a.neg.add (b.const_mul 2)).sub c).congr' (Eventually.of_forall fun i => by unfold State.dc; ring)
    have dd : Tendsto (fun i => t i*(p i).dd) atTop (𝓝 (C-B)) :=
      (c.sub b).congr' (Eventually.of_forall fun i => by unfold State.dd; ring)
    have db : Tendsto (fun i => t i*(p i).db) atTop (𝓝 (r 3*A-2*r 4*B)) := by
      have h₁ := ((hH.mul a).sub ((hI.mul b).const_mul 2)).add (hJ.mul c)
      rw [zero_mul,add_zero,← mul_assoc] at h₁
      exact h₁.congr' (Eventually.of_forall fun i => by unfold State.db; ring)
    have dw : Tendsto (fun i => t i*(p i).dw) atTop (𝓝 (r 4*B)) := by
      have h₁ := (hI.mul b).sub (hJ.mul c)
      rw [zero_mul,sub_zero] at h₁
      exact h₁.congr' (Eventually.of_forall fun i => by unfold State.dw; ring)
    have e := (tendsto_const_nhds (x := (2:ℝ))).sub ((curvature.comp hs).const_mul (3/2))
    rw [mul_zero,sub_zero] at e
    have j := (((dv.const_mul 4).add (dc.const_mul 3)).add (dd.const_mul 4)).sub
      ((speed.comp hs).const_mul 33)
    rw [show (33:ℝ)*(1/2) = 33/2 by norm_num] at j
    exact (hl.sub (e.mul (norm_limit dv dc dd db dw))).add j

end
end GeneralizedIntervalArithmetic.XorScaled
