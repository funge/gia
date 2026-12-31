import XorOrbit

namespace GeneralizedIntervalArithmetic.XorOrbit
open Real (exp exp_pos)
open LogisticModelInference (sigmoid_range sigmoid_strictMono)
open SigmoidXorStep (L)
open XorRateBounds (scale)
noncomputable section

theorem mass_bounds (x : ℝ) : 0 ≤ mass x ∧ mass x ≤ err x ^ 2 / 2 := by
  obtain ⟨l,u⟩ : 0 < err x ∧ err x < 1 := sigmoid_range _
  unfold mass
  exact ⟨by have := sub_pos.mpr u; positivity,by linarith only [pow_pos l 3]⟩

namespace State
variable {p : State}

structure Small (p : State) : Prop where
  low : L p.point ≤ 1/5800
  product : L p.point * p.v^2 ≤ 1/5
  x : p.v/10 ≤ p.x
  y : p.v/10 ≤ p.y
  z : p.v/10 ≤ p.z
  total : 12 ≤ p.x + 2*p.y + p.z

private theorem margin {x l : ℝ} (hl : 0 < l) (hu : l ≤ 1/5800)
    (he : err x ^ 2 ≤ 2*l) : scale l ≤ x := by
  have h := XorRateBounds.margin (z := -x) (y := 0) hl hu (Or.inl rfl) (by simpa [err] using he)
  obtain ⟨a,b⟩ : 0 < err x ∧ err x < 1 := sigmoid_range _
  have m : 3 ≤ scale l := by
    have hh := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 5800) hl)
    unfold scale XorRateBounds.shift
    linarith only [hh,hu]
  have hx : scale l + 1/2 ≤ (1-err x)*x := by
    apply le_of_mul_le_mul_left _ (pow_pos a 2)
    simp only [XorDescentBounds.delta,SigmoidBackprop.slope,sub_zero,← show err x = LogisticModelInference.sigmoid (-x) from rfl] at h
    linarith only [h]
  by_contra! hh
  linarith only [hx,mul_lt_mul_of_pos_left hh (sub_pos.mpr b),
    mul_nonneg a.le (by linarith : 0 ≤ scale l)]

theorem small (n : ℕ) (hn : 100000 ≤ n) : Small (orbit n) := by
  have h := XorRate.invariant n hn
  have hp := (XorConvergence.invariant n hn).2
  rw [← exact_run] at h hp
  let p := orbit n
  have hl := XorDescent.positive p.point
  have hu : L p.point ≤ 1/5800 := h.1
  have hv : p.v^2 ≤ XorDescent.sizeSq p.point := by
    simp [XorDescent.sizeSq,point]; nlinarith
  have hs : 3 ≤ scale (L p.point) := by
    have hh := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 5800) hl)
    unfold scale XorRateBounds.shift
    linarith only [hh,hu]
  have hvs : p.v/10 ≤ scale (L p.point) := by
    have hb : p.v^2 ≤ 85 * scale (L p.point)^2 := hv.trans h.2
    nlinarith only [hb,hs]
  have hx := margin (x := p.x) hl hu (by rw [batch]; nlinarith)
  have hy := margin (x := p.y) hl hu (by rw [batch]; nlinarith)
  have hz := margin (x := p.z) hl hu (by rw [batch]; nlinarith)
  exact ⟨hu,(mul_le_mul_of_nonneg_left hv hl.le).trans hp,hvs.trans hx,hvs.trans hy,hvs.trans hz,
    by change 12 ≤ p.x + 2*p.y + p.z; linarith only [hx,hy,hz,hs]⟩

theorem masses (p : State) : 0 ≤ p.A ∧ 0 ≤ p.B ∧ 0 ≤ p.C ∧ p.A+2*p.B+p.C ≤ L p.point := by
  refine ⟨(mass_bounds _).1,(mass_bounds _).1,(mass_bounds _).1,?_⟩
  rw [batch,A,B,C]
  linarith only [(mass_bounds p.x).2,(mass_bounds p.y).2,(mass_bounds p.z).2]

theorem changes (p : State) :
    |p.dv| ≤ L p.point ∧ |p.dc| ≤ L p.point ∧ |p.dd| ≤ L p.point := by
  obtain ⟨ha,hb,hc,h⟩ := p.masses
  obtain ⟨al,au⟩ : 0 < p.a ∧ p.a < 1 := sigmoid_range _
  obtain ⟨fl,fu⟩ : 0 < p.f ∧ p.f < 1 := sigmoid_range _
  obtain ⟨gl,gu⟩ : 0 < p.g ∧ p.g < 1 := sigmoid_range _
  simp only [abs_le,dv,dc,dd]
  have ha' := mul_le_of_le_one_left ha au.le
  have hb' := mul_le_of_le_one_left hb fu.le
  have hc' := mul_le_of_le_one_left hc gu.le
  have a₀ := mul_nonneg al.le ha
  have b₀ := mul_nonneg fl.le hb
  have c₀ := mul_nonneg gl.le hc
  constructor <;> repeat' first | constructor | linarith

-- The exponential of the common hidden weight converts sigmoid slopes
-- at the two nonzero inputs to expressions in neighboring activations.
theorem odds (p : State) :
    exp p.w * p.f * (1-p.a) = p.a * (1-p.f) ∧
    exp p.w * p.g * (1-p.f) = p.f * (1-p.g) := by
  have h (u w : ℝ) : exp w * LogisticModelInference.sigmoid (u-w) *
      (1-LogisticModelInference.sigmoid u) =
      LogisticModelInference.sigmoid u * (1-LogisticModelInference.sigmoid (u-w)) := by
    unfold LogisticModelInference.sigmoid
    rw [Real.exp_sub]
    have := exp_pos w
    have := exp_pos u
    field_simp
    ring
  exact ⟨h _ _,by unfold g f; rw [show p.b-2*p.w = p.b-p.w-p.w by ring]; exact h _ _⟩

structure Stable (p : State) : Prop where
  vpos : 0 < p.v
  wpos : 0 < p.w
  reserve : p.c^2 / 2 ≤ exp p.w

structure Sep (p : State) : Prop where
  v : 10 ≤ p.v
  a : 2/5 ≤ p.a
  f : p.f ≤ 2/5
  g : p.g ≤ p.f/2
  c : (2*p.f - p.g + 3/10)*p.v ≤ p.c
  big : 2*p.c + p.v/100 ≤ exp p.w * p.I
  tiny : exp p.w * p.J ≤ p.c - p.v/100

private theorem poly {a f : ℝ} (ha : 2/5 ≤ a)
    (hf : 3/2*f + 2/5 ≤ a) :
    (2*a-19/100)*(1-a) ≤ a*(1-f)^2 := by
  linarith only [mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ a),
    mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg f),sq_nonneg (a-1/2),ha]

theorem separate (s : Small p) (r : Stable p) : Sep p := by
  obtain ⟨al,au⟩ : 0 < p.a ∧ p.a < 1 := sigmoid_range _
  obtain ⟨fl,fu⟩ : 0 < p.f ∧ p.f < 1 := sigmoid_range _
  obtain ⟨gl,gu⟩ : 0 < p.g ∧ p.g < 1 := sigmoid_range _
  have gf : p.g ≤ p.f := sigmoid_strictMono.monotone (by linarith only [r.wpos])
  have e : p.x + 2*p.y + p.z = p.v*(p.a-2*p.f+p.g) := by unfold x y z; ring
  have diff : 2/5 ≤ p.a-2*p.f+p.g := by
    apply le_of_mul_le_mul_left _ r.vpos
    linarith only [s.x,s.y,s.z,e]
  have hv : 10 ≤ p.v := by
    linarith only [s.total,e,mul_le_of_le_one_right r.vpos.le
      (show p.a-2*p.f+p.g ≤ 1 by linarith)]
  have af : 2/5 ≤ p.a-p.f := by linarith
  have aa : 2/5 ≤ p.a := by linarith
  have ff : p.f ≤ 3/5 := by linarith
  have k : 4 ≤ exp p.w := by
    have h : p.f*(1-p.a) ≤ 9/100 := by nlinarith [sq_nonneg (p.f-(1-p.a))]
    apply le_of_mul_le_mul_right _ (mul_pos fl (sub_pos.mpr au))
    linarith only [h,af,p.odds.1]
  have gg : p.g ≤ p.f/2 := by
    have l := mul_le_mul_of_nonneg_right k (mul_nonneg gl.le (sub_nonneg.mpr fu.le))
    linarith only [l,p.odds.2,mul_le_mul_of_nonneg_right ff gl.le,gl]
  have f₀ : p.f ≤ 2/5 := by linarith
  have c₀ : (2*p.f - p.g + 3/10)*p.v ≤ p.c := by
    have h := s.y
    have h' := s.z
    unfold y at h
    unfold z at h'
    linarith only [h,h']
  refine ⟨hv,aa,f₀,gg,c₀,?_,?_⟩
  · have h := s.x
    unfold x at h
    refine le_trans (b := p.v*(2*p.a-19/100)) (by linarith only [h]) ?_
    apply le_of_mul_le_mul_right _ (sub_pos.mpr au)
    unfold I
    linarith only [mul_le_mul_of_nonneg_left (poly aa (by linarith : 3/2*p.f+2/5 ≤ p.a)) r.vpos.le,
      congrArg (fun t => p.v*t*(1-p.f)) p.odds.1]
  · have j : exp p.w*p.g*(1-p.g) ≤ 5/3*p.f := by
      have hj : exp p.w*p.g ≤ 5/3*p.f := by
        linarith only [p.odds.2,mul_le_mul_of_nonneg_left f₀
          (mul_pos (exp_pos p.w) gl).le,mul_pos fl gl]
      exact (mul_le_of_le_one_right (mul_pos (exp_pos _) gl).le (by linarith)).trans hj
    unfold J
    linarith only [mul_le_mul_of_nonneg_left j r.vpos.le,c₀,
      mul_le_mul_of_nonneg_left (by linarith : 5/3*p.f ≤ 2*p.f-p.g+29/100) r.vpos.le]

theorem cpos (h : Sep p) : 3/10*p.v ≤ p.c := by
  have f₀ : 0 < p.f := (sigmoid_range _).1
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [h.g,f₀]) (by linarith only [h.v])) h.c

theorem preserve (s : Small p) (r : Stable p) : Stable p.next := by
  have h := separate s r
  obtain ⟨ha,hb,hc,ht⟩ := p.masses
  have hd := abs_le.mp p.changes.2.1
  have h₁ : p.c*p.dc + p.dc^2/2 ≤ exp p.w*p.dw := by
    have h₂ : 1 ≤ p.c := by linarith only [cpos h,h.v]
    have h₃ : p.v/100 ≥ 1/10 := by linarith only [h.v]
    have ds : p.dc^2/2 ≤ (p.A+2*p.B+p.C)/100 := by
      have dp : |p.dc| ≤ p.A+2*p.B+p.C := by rw [abs_le,dc]; constructor <;> linarith
      linarith only [sq_abs p.dc,dp,mul_le_mul_of_nonneg_right
        (p.changes.2.1.trans (s.low.trans (by norm_num : (1:ℝ)/5800 ≤ 1/50))) (abs_nonneg p.dc)]
    unfold dc dw; unfold dc at ds
    linarith only [ds,mul_le_mul_of_nonneg_right h.big hb,mul_le_mul_of_nonneg_right h.tiny hc,
      mul_le_mul_of_nonneg_right h₂ ha,mul_le_mul_of_nonneg_right h₃ hb,
      mul_le_mul_of_nonneg_right h₃ hc,ha,hb,hc]
  have h₄ : (p.c+p.dc)^2/2 ≤ exp (p.w+p.dw) := by
    rw [Real.exp_add]
    linarith only [r.reserve,h₁,mul_le_mul_of_nonneg_left (Real.add_one_le_exp p.dw) (exp_pos p.w).le]
  refine ⟨show 0 < p.v+p.dv by linarith only [(abs_le.mp p.changes.1).1,s.low,h.v],?_,h₄⟩
  change 0 < p.w+p.dw
  rw [← Real.exp_lt_exp,Real.exp_zero]
  have : 2 ≤ p.c+p.dc := by linarith only [cpos h,h.v,hd.1,s.low]
  nlinarith only [this,h₄]

private theorem start : Stable (orbit 100000) := by
  have h := XorHundredThousand.enclosed 100000
  rw [XorHundredThousand.linked,← exact_run] at h
  have lower {a : XorGrid.I} {x : ℝ} (e : XorGrid.Enc XorFast.P a (-x))
      (u : a.2 ≤ -9*(XorGrid.scale XorFast.P:ℤ)) : 9 ≤ x := by
    have b : (a.2:ℝ) ≤ -9*(XorGrid.scale XorFast.P:ℝ) := by exact_mod_cast u
    exact neg_le_neg_iff.mp (le_of_mul_le_mul_right (e.2.trans b) (XorGrid.pos _))
  have hv := lower h.2.2.2.1 (by decide +kernel)
  have hw := lower (h.2.1 0) (by decide +kernel)
  have hc := XorConvergence.entry_bounds.2
  rw [← exact_run] at hc
  simp only [XorDescent.sizeSq,point] at hc
  generalize orbit 100000 = p at *
  refine ⟨by linarith,by linarith,?_⟩
  have e : (2:ℝ)^9 ≤ exp 9 := by
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) 9 using 1
    rw [← Real.exp_nat_mul]; norm_num
  refine le_trans ?_ (e.trans (Real.exp_le_exp.mpr hw))
  nlinarith only [hc,sq_nonneg (-p.v),sq_nonneg (-p.d)]

theorem stable (n : ℕ) (hn : 100000 ≤ n) : Stable (orbit n) := by
  induction n,hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih => exact preserve (small n hn) ih

-- The slopes need not be bounded separately. Only their mixed products
-- enter with the wrong sign in the change of the activation penalty.
theorem mixed (s : Small p) (r : Stable p) :
    p.v^2 * (1-p.a)*p.f ≤ 25 ∧ p.v^2*p.g ≤ 25 := by
  have h := separate s r
  have hk : p.v^2 ≤ 25 * exp p.w := by
    linarith only [pow_le_pow_left₀ (by have := r.vpos; positivity) (cpos h) 2,
      r.reserve, sq_nonneg p.v]
  obtain ⟨al,au⟩ : 0 < p.a ∧ p.a < 1 := sigmoid_range _
  obtain ⟨fl,fu⟩ : 0 < p.f ∧ p.f < 1 := sigmoid_range _
  obtain ⟨gl,gu⟩ : 0 < p.g ∧ p.g < 1 := sigmoid_range _
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg (sub_nonneg.mpr au.le) fl.le),
      p.odds.1,au,mul_pos al fl]
  · have h₁ : exp p.w*p.g ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_left h.f (mul_pos (exp_pos p.w) gl).le,
        p.odds.2,h.f,mul_pos fl gl]
    linarith only [h₁,mul_le_mul_of_nonneg_right hk gl.le]

end State
end
end GeneralizedIntervalArithmetic.XorOrbit
