import XorSeparation

namespace GeneralizedIntervalArithmetic.XorOrbit.State
open Real (exp exp_pos)
open LogisticModelInference (sigmoid sigmoid_range)
open SigmoidXorStep (L)
noncomputable section
variable {p : State}

def penalty (p : State) := p.v * (1-p.a+p.f)
def cost (p : State) := p.H^2*p.A + p.I^2*p.B

private theorem slopes (s : Small p) (r : Stable p) :
    p.H*p.I ≤ 25 ∧ p.I*p.J ≤ 25 ∧ p.J^2 ≤ 25 ∧
    0 ≤ p.H ∧ 0 ≤ p.I ∧ 0 ≤ p.J ∧ p.v*(1-p.a) ≤ 3*p.H ∧ p.v*p.f ≤ 2*p.I := by
  obtain ⟨al,au⟩ : 0 < p.a ∧ p.a < 1 := sigmoid_range _
  obtain ⟨fl,fu⟩ : 0 < p.f ∧ p.f < 1 := sigmoid_range _
  obtain ⟨gl,gu⟩ : 0 < p.g ∧ p.g < 1 := sigmoid_range _
  have hv := r.vpos
  have h := separate s r
  have a₀ := sub_pos.mpr au
  have f₀ := sub_pos.mpr fu
  have g₀ := sub_pos.mpr gu
  have hh : 0 ≤ p.H := by unfold H; positivity
  have hi : 0 ≤ p.I := by unfold I; positivity
  have hj : 0 ≤ p.J := by unfold J; positivity
  have h₁ : p.H ≤ p.v*(1-p.a) := by
    unfold H
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv.le au.le) a₀.le
  have h₂ : p.I ≤ p.v*p.f := by unfold I; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h₃ : p.J ≤ p.v*p.g := by unfold J; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h₄ : p.I ≤ p.v := h₂.trans (mul_le_of_le_one_right hv.le fu.le)
  have h₅ : p.J ≤ p.v := h₃.trans (mul_le_of_le_one_right hv.le gu.le)
  obtain ⟨m,k⟩ := mixed s r
  refine ⟨?_,?_,?_,hh,hi,hj,?_,?_⟩
  · linarith only [m,mul_le_mul h₁ h₂ hi (by positivity)]
  · linarith only [k,mul_le_mul h₄ h₃ hj hv.le]
  · linarith only [k,mul_le_mul h₅ h₃ hj hv.le]
  · unfold H
    linarith only [mul_le_mul_of_nonneg_left h.a (mul_pos hv a₀).le,mul_pos hv a₀]
  · unfold I
    linarith only [mul_le_mul_of_nonneg_left h.f (mul_pos hv fl).le,mul_pos hv fl]

private theorem squares {a b c h i j l v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+2*b+c ≤ l)
    (hv : 0 < v) (hs : v*l ≤ 1/50) :
    v*((h*a-2*i*b+j*c)^2+(h*a-2*i*b+j*c-(i*b-j*c))^2)/4 ≤
      (h^2*a+i^2*b+j^2*c)/4 := by
  have aux (u x : ℝ) (hx : 0 ≤ x) (hl : x ≤ l) : v*(u*x)^2 ≤ u^2*x/50 := by
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hl hv.le).trans hs) (mul_nonneg (sq_nonneg u) hx)]
  have q := XorDescentBounds.three (h*a) (-(2*i*b)) (j*c)
  have q' := XorDescentBounds.three (h*a) (-(3*i*b)) (2*j*c)
  linarith only [mul_le_mul_of_nonneg_left q hv.le,mul_le_mul_of_nonneg_left q' hv.le,
    aux h a ha (by linarith),aux i b hb (by linarith),aux j c hc (by linarith),
    mul_nonneg (sq_nonneg h) ha,mul_nonneg (sq_nonneg i) hb,mul_nonneg (sq_nonneg j) hc]

private theorem rem (u d : ℝ) :
    |sigmoid (u+d) - sigmoid u - SigmoidBackprop.slope (sigmoid u)*d| ≤ d^2/4 := by
  simpa only [add_sub_cancel_left] using XorDescentBounds.remainder u (u+d)

theorem penalty_step (s : Small p) (r : Stable p) :
    p.next.penalty - p.penalty ≤ 100 * L p.point - p.cost/2 := by
  obtain ⟨ha,hb,hc,ht⟩ := p.masses
  obtain ⟨m,k,j,hh,hi,hj,_,_⟩ := slopes s r
  have hv := r.vpos
  have l := XorDescent.positive p.point
  have vl : p.v * L p.point ≤ 1/50 := by
    have h := (separate s r).v
    linarith only [s.product,mul_le_mul_of_nonneg_right (show 10*p.v ≤ p.v^2 by nlinarith) l.le]
  have q : p.v*(p.db^2+(p.db-p.dw)^2)/4 ≤ (p.H^2*p.A+p.I^2*p.B+p.J^2*p.C)/4 :=
    squares ha hb hc ht hv vl
  have u : p.v*((p.next.f-p.f)-(p.next.a-p.a)) ≤
      p.I*(p.db-p.dw) - p.H*p.db + p.v*(p.db^2+(p.db-p.dw)^2)/4 := by
    have h₀ : p.next.a = sigmoid (p.b+p.db) := rfl
    have h₁ : p.next.f = sigmoid (p.b-p.w+(p.db-p.dw)) := by unfold f next; congr 1; ring
    rw [h₀,h₁]
    unfold H I a f
    have b := (abs_le.mp (rem p.b p.db)).1
    have w := (abs_le.mp (rem (p.b-p.w) (p.db-p.dw))).2
    unfold SigmoidBackprop.slope at b w
    linarith only [mul_le_mul_of_nonneg_left b hv.le,mul_le_mul_of_nonneg_left w hv.le]
  have t : p.I*(p.db-p.dw) - p.H*p.db ≤ 75*L p.point - p.cost := by
    unfold db dw cost
    linarith only [ht,ha,hb,hc,mul_le_mul_of_nonneg_right m ha,mul_le_mul_of_nonneg_right m hb,
      mul_le_mul_of_nonneg_right k hc,mul_nonneg (mul_nonneg hh hj) hc,mul_nonneg (sq_nonneg p.I) hb]
  have dv' : p.dv*(1-p.next.a+p.next.f) ≤ 2*L p.point := by
    obtain ⟨al,au⟩ : 0 < p.next.a ∧ p.next.a < 1 := sigmoid_range _
    obtain ⟨fl,fu⟩ : 0 < p.next.f ∧ p.next.f < 1 := sigmoid_range _
    rw [mul_comm 2]
    exact mul_le_mul ((abs_le.mp p.changes.1).2) (by linarith) (by linarith) l.le
  unfold penalty
  rw [show p.next.v = p.v+p.dv by rfl]
  unfold cost at t ⊢
  linarith only [dv',t,u,q,ht,ha,hb,hc,l,mul_le_mul_of_nonneg_right j hc,
    mul_nonneg (sq_nonneg p.H) ha,mul_nonneg (sq_nonneg p.I) hb]

-- Compare the readout with (4m,3m,-2m,-2m) in magnitude coordinates.
def distSq (p : State) (m : ℝ) := (p.v-4*m)^2 + (p.c-3*m)^2 + 2*(p.d-2*m)^2
def gap (p : State) (m : ℝ) := 4*(p.v-4*m)+3*(p.c-3*m)+4*(p.d-2*m)
def potential (p : State) (m : ℝ) := p.distSq m + p.penalty

structure Target (p : State) (m : ℝ) : Prop where
  pos : 0 ≤ m
  x : m ≤ p.x
  y : m ≤ p.y
  z : m ≤ p.z

variable {m t : ℝ}

theorem offsets (r : Stable p) (h : Target p m) :
    0 ≤ p.d-2*m ∧ p.d-2*m ≤ p.c-3*m ∧ p.c-3*m ≤ p.v-4*m ∧
    0 ≤ p.penalty ∧ p.penalty ≤ p.v-4*m := by
  have gf : p.g ≤ p.f := LogisticModelInference.sigmoid_strictMono.monotone
    (by linarith only [r.wpos])
  have ha : p.a < 1 := (sigmoid_range _).2
  have hf : 0 < p.f := (sigmoid_range _).1
  obtain ⟨_,hx,hy,hz⟩ := h
  unfold x at hx
  unfold y at hy
  unfold z at hz
  have hd : 0 ≤ p.d-2*m := by linarith only [hy,hz,mul_le_mul_of_nonneg_left gf r.vpos.le]
  unfold penalty
  exact ⟨hd,by linarith only [hy,mul_pos r.vpos hf],
    by linarith only [hx,mul_lt_of_lt_one_right r.vpos ha],
    mul_nonneg r.vpos.le (by linarith),by linarith only [hx,hy,hd]⟩

private theorem tail_mass {u : ℝ} (hu : m ≤ u) (ht : t = 400*exp m^2) :
    t*mass u*(u-m) ≤ 200 := by
  have he : (u-m)*exp m^2 ≤ (1+exp u)^2 := by
    have h := Real.add_one_le_exp (u-m+(u-m))
    rw [Real.exp_add,Real.exp_sub,← sq,div_pow,le_div_iff₀ (by positivity)] at h
    linarith only [h,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (exp m)),
      sq_nonneg (exp m),exp_pos u]
  have ht' : 0 ≤ t := by rw [ht]; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_bounds u).2 ht')
    (sub_nonneg.mpr hu)).trans ?_
  rw [err_formula,ht]
  have := exp_pos u
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

private def work (p : State) (m : ℝ) :=
  (p.v-4*m)*p.dv + (p.c-3*m)*p.dc + 2*(p.d-2*m)*p.dd

private theorem work_bound (s : Small p) (r : Stable p) (h : Target p m)
    (ht : t = 400*exp m^2) :
    2*t*p.work m ≤ 1600 + t*(p.cost/2 + 18*L p.point) := by
  have hp : 0 < t := by rw [ht]; positivity
  obtain ⟨hd,hc,hv,_,_⟩ := offsets r h
  obtain ⟨_,_,_,hh,hi,_,ha,hf⟩ := slopes s r
  obtain ⟨al,au⟩ : 0 < p.a ∧ p.a < 1 := sigmoid_range _
  have fl : 0 < p.f := (sigmoid_range _).1
  have h₀ : 4*m ≤ p.v := by linarith only [hd,hc,hv]
  have a : 8*m*(1-p.a) ≤ p.H^2/2 + 18 := by
    linarith only [ha,mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr au.le),sq_nonneg (p.H-6)]
  have b : 16*m*p.f ≤ p.I^2/2 + 32 := by
    linarith only [hf,mul_le_mul_of_nonneg_right h₀ fl.le,sq_nonneg (p.I-8)]
  have g : 0 ≤ 8*m*p.g := by
    have hg : 0 < p.g := (sigmoid_range _).1
    have hm := h.pos
    positivity
  have eq : p.work m = p.A*(p.x-m)+2*p.B*(p.y-m)+p.C*(p.z-m) +
      4*m*(1-p.a)*p.A + 8*m*p.f*p.B - 4*m*p.g*p.C := by
    unfold work dv dc dd x y z
    ring
  obtain ⟨hA,hB,hC,hL⟩ := p.masses
  have ub : 2*(4*m*(1-p.a)*p.A + 8*m*p.f*p.B - 4*m*p.g*p.C) ≤
      p.cost/2 + 18*L p.point := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right a hA,mul_le_mul_of_nonneg_right b hB,
      mul_nonneg g hC,hL,hB,hC]
  have tx : t*p.A*(p.x-m) ≤ 200 := tail_mass h.x ht
  have ty : t*p.B*(p.y-m) ≤ 200 := tail_mass h.y ht
  have tz : t*p.C*(p.z-m) ≤ 200 := tail_mass h.z ht
  rw [eq]
  linarith only [tx,ty,tz,mul_le_mul_of_nonneg_left ub hp.le]

private theorem change_sq {d l : ℝ} (h : |d| ≤ l) (hl : l ≤ 1/5800) : d^2 ≤ l := by
  linarith only [sq_abs d,h,mul_le_of_le_one_left (abs_nonneg d) (h.trans (by linarith))]

-- Shift the comparison point by j. Its motion contributes a negative
-- term proportional to the distance along the reference direction.
theorem drift (s : Small p) (r : Stable p) (h : Target p m)
    (ht : t = 400*exp m^2) (hl : t*L p.point ≤ 50)
    {j : ℝ} (hj : 1/4 ≤ t*j) (hj' : t*j ≤ 1/2) (hu : j ≤ 1) :
    t*(p.next.potential (m+j) - p.potential m) ≤ 10000 - p.gap m/2 := by
  have hp : 0 < t := by rw [ht]; positivity
  obtain ⟨hd,hc,hv,_,_⟩ := offsets r h
  have gap₀ : 0 ≤ p.gap m := by unfold gap; linarith only [hd,hc,hv]
  obtain ⟨v,c,d⟩ := p.changes
  have q : p.dv^2 + p.dc^2 + 2*p.dd^2 ≤ 4*L p.point := by
    linarith only [change_sq v s.low,change_sq c s.low,change_sq d s.low]
  have u : -(4*p.dv+3*p.dc+4*p.dd) ≤ 1 := by
    linarith only [(abs_le.mp v).1,(abs_le.mp c).1,(abs_le.mp d).1,s.low]
  have eq : p.next.distSq (m+j) - p.distSq m =
      2*p.work m + (p.dv^2+p.dc^2+2*p.dd^2) - 2*j*p.gap m +
      2*j*(-(4*p.dv+3*p.dc+4*p.dd)) + 33*j^2 := by
    unfold distSq next work gap
    ring
  unfold potential
  have b : 0 ≤ t*j := by linarith
  linarith only [congrArg (fun x => t*x) eq,work_bound s r h ht,hl,hj',
    mul_le_mul_of_nonneg_left q hp.le,mul_le_mul_of_nonneg_left (penalty_step s r) hp.le,
    mul_le_mul_of_nonneg_right hj gap₀,mul_le_mul_of_nonneg_left hu b,
    mul_le_mul_of_nonneg_left u b]

theorem maintain (s : Small p) (r : Stable p) (h : Target p m)
    (ht : t = 400*exp m^2) (hl : t*L p.point ≤ 50)
    {j : ℝ} (hj : 1/4 ≤ t*j) (hj' : t*j ≤ 1/2) (hu : j ≤ 1)
    {K : ℝ} (hk : 49000000 ≤ K) (old : p.potential m ≤ K) :
    p.next.potential (m+j) ≤ K := by
  have ht₀ : 1 ≤ t := by
    have := Real.add_one_le_exp m
    have := h.pos
    rw [ht]
    nlinarith [Real.add_one_le_exp m]
  have dt := drift s r h ht hl hj hj' hu
  apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
  by_cases big : 20000 ≤ p.gap m
  · linarith only [dt,big,mul_le_mul_of_nonneg_left old (by linarith : 0 ≤ t)]
  obtain ⟨hd,hc,hv,h₁,h₂⟩ := offsets r h
  unfold gap at big dt
  have low : p.potential m + 10000 ≤ K := by
    unfold potential distSq
    have v : p.v-4*m ≤ 5000 := by linarith
    have c : 0 ≤ p.c-3*m := hd.trans hc
    have a : 0 ≤ p.v-4*m := c.trans hv
    have k : p.c-3*m ≤ 3000 := by linarith only [big,hd,hv]
    have j : p.d-2*m ≤ 2000 := by linarith only [big,hc,hv]
    linarith only [pow_le_pow_left₀ a v 2,pow_le_pow_left₀ c k 2,
      pow_le_pow_left₀ hd j 2,h₂,hk,v]
  linarith only [dt,hd,hc,hv,ht₀,mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ t)]

end
end GeneralizedIntervalArithmetic.XorOrbit.State
