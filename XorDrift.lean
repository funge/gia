import XorParameters

namespace GeneralizedIntervalArithmetic.XorDrift
open XorOrbit XorScaled XorGrowth XorTightRate XorHidden
open Real (log exp exp_pos)
open Filter Topology
noncomputable section

abbrev SeqR := ℕ → ℝ
abbrev Lim (f : SeqR) (c : ℝ) := Tendsto f atTop (𝓝 c)
def D (f : SeqR) (n : ℕ) := time n * (f (n+1)-f n)
def v (n : ℕ) := (orbit n).v
def V (n : ℕ) := v n ^ 2
def ell (n : ℕ) := log (s n)

theorem adjust {u f : SeqR} {a b : ℝ} (h : Lim u a) (e : a = b)
    (eq : ∀ n, u n = f n) : Lim f b := e ▸ h.congr' (Eventually.of_forall eq)

theorem const (a : ℝ) : Lim (fun _ => a) a := tendsto_const_nhds
theorem vt : Tendsto v atTop atTop := readout_top
theorem Vt : Tendsto V atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp vt
theorem ltTop : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp s_top

theorem logs : Lim (D s) 1 := by
  refine adjust (speed.const_mul 2) (by norm_num) fun n => ?_
  unfold target s D
  rw [Real.log_div (time_pos _).ne' (by norm_num),Real.log_div (time_pos _).ne' (by norm_num)]
  ring

theorem small_step {f : SeqR} {c : ℝ} (h : Lim (D f) c) :
    Lim (fun n => f (n+1)-f n) 0 :=
  (h.div_atTop time_top).congr' (Eventually.of_forall fun n =>
    mul_div_cancel_left₀ _ (time_pos n).ne')

theorem slow : Lim (fun n => v n * D ell n) 2 := by
  have h := ((small_step logs).div_atTop s_top).add_const 1
  rw [zero_add] at h
  have k : Lim (fun n => ell (n+1)-ell n) 0 := by
    refine adjust (h.log one_ne_zero) Real.log_one fun n => ?_
    unfold ell
    rw [sub_div,div_self (s_pos n).ne',sub_add_cancel,Real.log_div (s_pos _).ne' (s_pos _).ne']
  have p := phi_limit k
  have z := (XorReadout.relative.mul logs).div p one_ne_zero
  norm_num at z
  refine z.congr' ?_
  filter_upwards [p.eventually_const_lt zero_lt_one] with n hn
  simp only [Pi.div_apply]
  rw [div_eq_iff hn.ne']
  change v n / s n * D s n = _
  have e := phi_mul (ell (n+1)-ell n)
  rw [Real.exp_sub,ell,ell,Real.exp_log (s_pos _),Real.exp_log (s_pos _)] at e
  unfold D ell
  have := s_pos n
  field_simp at e ⊢
  linear_combination -v n * time n * e

theorem poly (k : ℕ) : Lim (fun n => v n ^ k / time n) 0 := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp s_top)
  refine adjust ((XorReadout.relative.pow k).mul h) (by ring) fun n => ?_
  change ((v n / s n)^k * (s n^k * exp (-s n))) = _
  rw [Real.exp_neg,show exp (s n) = time n from Real.exp_log (time_pos n),div_pow]
  have := s_pos n
  have := time_pos n
  field_simp

theorem negligible {f : SeqR} {c : ℝ} (h : Lim (D f) c) (k : ℕ) :
    Lim (fun n => v n ^ k * (f (n+1)-f n)) 0 := by
  refine adjust ((poly k).mul h) (by ring) fun n => ?_
  unfold D
  have := time_pos n
  field_simp
  ring

theorem phi_small {f R : SeqR} (h : Lim f 0)
    (k : Lim (fun n => R n * f n) 0) :
    Lim (fun n => R n * (phi (f n)-1)) 0 := by
  have e : ∀ᶠ n in atTop, |R n*(phi (f n)-1)| ≤ |R n*f n| := by
    filter_upwards [h.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)] with n hn
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases hz : f n = 0
    · simp [hz,phi]
    rw [← mul_le_mul_iff_of_pos_right (abs_pos.mpr hz),← abs_mul,sub_mul,phi_mul,one_mul,
      ← sq,sq_abs]
    exact Real.abs_exp_sub_one_sub_id_le hn.le
  have r : Lim (fun n => |R n*f n|) 0 := by simpa using k.abs
  have l := r.neg
  rw [neg_zero] at l
  exact l.squeeze' r (e.mono fun _ he => (abs_le.mp he).1) (e.mono fun _ he => (abs_le.mp he).2)

-- A growing reference sequence supplies the divergent comparison sum.
theorem reject {w l f : SeqR} {a δ : ℝ} (top : Tendsto l atTop atTop)
    (hw : ∀ᶠ n in atTop, 0 < w n) (hl : Lim (fun n => w n * D l n) a)
    (hd : 0 < δ) (step : ∀ᶠ n in atTop, 0 ≤ f (n+1) → w n * D f n ≤ -δ) :
    ∀ᶠ n in atTop, f n < 0 := by
  let b := |a|+1
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.and (step.and
    (hl.eventually_lt_const (show a < b by unfold b; linarith [le_abs_self a]))))
  have drop (n : ℕ) (hn : N ≤ n) (h : 0 ≤ f (n+1)) :
      f (n+1) < f n ∧ b*f (n+1)+δ*l (n+1) ≤ b*f n+δ*l n := by
    obtain ⟨p,q,r⟩ := hN n hn
    have u := q h
    unfold D at u r
    constructor
    · apply lt_of_sub_neg
      apply neg_of_mul_neg_right _ (time_pos n).le
      apply neg_of_mul_neg_right _ p.le
      linarith
    · apply le_of_mul_le_mul_left _ (time_pos n)
      apply le_of_mul_le_mul_left _ p
      linarith only [mul_le_mul_of_nonneg_left u bp.le,mul_le_mul_of_nonneg_left r.le hd.le]
  have entry : ∃ k ≥ N, f k < 0 := by
    by_contra! bad
    have dec (n : ℕ) (hn : N ≤ n) : b*f n+δ*l n ≤ b*f N+δ*l N := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (drop n hn (bad _ (Nat.le_succ_of_le hn))).2.trans ih
    obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop N).and
      ((top.const_mul_atTop hd).eventually (eventually_gt_atTop (b*f N+δ*l N)))).exists
    linarith only [hg,dec n hn,mul_nonneg bp.le (bad n hn)]
  obtain ⟨k,hk,hf⟩ := entry
  refine eventually_atTop.mpr ⟨k,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hf
  | succ n hn ih =>
    apply lt_of_not_ge
    intro bad
    exact not_le.mpr ((drop n (hk.trans hn) bad).1.trans ih) bad

theorem track {w l f k : SeqR} {a b c : ℝ} (top : Tendsto l atTop atTop)
    (hw : ∀ᶠ n in atTop, 1 ≤ w n) (hl : Lim (fun n => w n * D l n) a)
    (hk : Lim k b) (hb : 0 < b)
    (h : Lim (fun n => w n * D f n + k n*f n) (b*c)) : Lim f c := by
  have pos := hw.mono fun _ hn => zero_lt_one.trans_le hn
  have bound : ∀ᶠ n in atTop, 0 ≤ w n*time n-k n := by
    filter_upwards [hw,time_top.eventually (eventually_ge_atTop (b+1)),
      hk.eventually_lt_const (show b < b+1 by linarith)] with n hn ht hu
    nlinarith [time_pos n]
  apply tendsto_order.2
  constructor
  · intro x hx
    have hpos := mul_pos hb (sub_pos.mpr hx)
    have u := ((hk.mul_const x).sub h).eventually_lt_const
      (show b*x-b*c < -(b*(c-x)/2) by linarith)
    have e := reject (f := fun n => x-f n) top pos hl (half_pos hpos) (by
      filter_upwards [bound,u,hk.eventually_const_lt hb] with n hn hu hp h'
      simp only [D] at *
      rcases le_total (f n) x with hi|hi
      · linarith only [hu,mul_nonneg hp.le (sub_nonneg.mpr hi)]
      · linarith only [hu,hpos,mul_nonneg hn (sub_nonneg.mpr hi),
          mul_nonneg (add_nonneg hn hp.le) h'])
    exact e.mono fun _ hn => sub_neg.mp hn
  · intro x hx
    have hpos := mul_pos hb (sub_pos.mpr hx)
    have u := (h.sub (hk.mul_const x)).eventually_lt_const
      (show b*c-b*x < -(b*(x-c)/2) by linarith)
    have e := reject (f := fun n => f n-x) top pos hl (half_pos hpos) (by
      filter_upwards [bound,u,hk.eventually_const_lt hb] with n hn hu hp h'
      simp only [D] at *
      rcases le_total x (f n) with hi|hi
      · linarith only [hu,mul_nonneg hp.le (sub_nonneg.mpr hi)]
      · linarith only [hu,hpos,mul_nonneg hn (sub_nonneg.mpr hi),
          mul_nonneg (add_nonneg hn hp.le) h'])
    exact e.mono fun _ hn => sub_neg.mp hn

theorem integrate {f : SeqR} {c : ℝ} (h : Lim (fun n => v n * D f n) (2*c)) :
    Lim (fun n => f n/ell n) c := by
  have pos := vt.eventually (eventually_gt_atTop 0)
  have lp := ltTop.eventually (eventually_gt_atTop 0)
  apply tendsto_order.2
  constructor
  · intro x hx
    have u := ((slow.const_mul x).sub h).eventually_lt_const
      (show x*2-2*c < -(c-x) by linarith)
    have e := reject (f := fun n => x*ell n-f n) ltTop pos slow (sub_pos.mpr hx) (by
      filter_upwards [u] with n hn _
      simp only [D] at *
      linarith only [hn])
    filter_upwards [lp,e] with n hn he
    exact (lt_div_iff₀ hn).mpr (sub_neg.mp he)
  · intro x hx
    have u := (h.sub (slow.const_mul x)).eventually_lt_const
      (show 2*c-x*2 < -(x-c) by linarith)
    have e := reject (f := fun n => f n-x*ell n) ltTop pos slow (sub_pos.mpr hx) (by
      filter_upwards [u] with n hn _
      simp only [D] at *
      linarith only [hn])
    filter_upwards [lp,e] with n hn he
    exact (div_lt_iff₀ hn).mpr (sub_neg.mp he)

def W (n : ℕ) := V n / ell n
def Z (n : ℕ) := V n ^ 2

theorem Zt : Tendsto Z atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Vt

theorem Wt : Tendsto W atTop atTop := by
  have h := (XorReadout.relative.pos_mul_atTop (by norm_num) vt)
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [ltTop.eventually (eventually_gt_atTop 0),vt.eventually (eventually_gt_atTop 0)]
    with n hn hp
  change v n/s n*v n ≤ v n^2/ell n
  rw [div_mul_eq_mul_div,← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hn
    ((Real.log_le_sub_one_of_pos (s_pos n)).trans (by linarith))

/-- A first-order expansion in 1/R. -/
structure Jet (R f : SeqR) (a b : ℝ) : Prop where
  base : Lim f a
  term : Lim (fun n => R n * (f n-a)) b

namespace Jet
variable {R f g : SeqR} {a b c d : ℝ}

theorem zero (h : Lim (fun n => R n * f n) b) (t : Tendsto R atTop atTop) :
    Jet R f 0 b := by
  refine ⟨(h.div_atTop t).congr' ?_,by simpa using h⟩
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

theorem fixed (R : SeqR) (a : ℝ) : Jet R (fun _ => a) a 0 :=
  ⟨const _,by simp [Lim]⟩

theorem add (h : Jet R f a b) (k : Jet R g c d) :
    Jet R (fun n => f n+g n) (a+c) (b+d) :=
  ⟨h.base.add k.base,adjust (h.term.add k.term) rfl fun n => by ring⟩

theorem sub (h : Jet R f a b) (k : Jet R g c d) :
    Jet R (fun n => f n-g n) (a-c) (b-d) :=
  ⟨h.base.sub k.base,adjust (h.term.sub k.term) rfl fun n => by ring⟩

theorem mul (h : Jet R f a b) (k : Jet R g c d) :
    Jet R (fun n => f n*g n) (a*c) (b*c+a*d) :=
  ⟨h.base.mul k.base,adjust ((h.term.mul k.base).add (k.term.const_mul a)) rfl fun n => by ring⟩

theorem smul (h : Jet R f a b) (x : ℝ) :
    Jet R (fun n => x*f n) (x*a) (x*b) :=
  ⟨h.base.const_mul x,adjust (h.term.const_mul x) rfl fun n => by ring⟩

theorem coarse (h : Jet V f a b) : Jet W f a 0 := by
  refine ⟨h.base,adjust (h.term.div_atTop ltTop) rfl fun n => ?_⟩
  unfold W
  ring

theorem weaken (h : Jet Z f a b) : Jet V f a 0 := by
  refine ⟨h.base,(h.term.div_atTop Vt).congr' ?_⟩
  filter_upwards [Vt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Z,sq,mul_assoc,mul_div_cancel_left₀ _ hn.ne']

theorem map (h : Jet R f a b) (ha : a = c) (hb : b = d) (e : ∀ n, f n = g n) :
    Jet R g c d := by rwa [← ha,← hb,← funext e]

end Jet

-- Difference of a decreasing sigmoid after a log-odds increment.
def fac (u d : SeqR) (n : ℕ) := (1-u (n+1))*phi (-d n)

theorem logistic_step {u d : SeqR} (h : ∀ n, 0 < u n)
    (eq : ∀ n, 1/u (n+1)-1 = (1/u n-1)*exp (d n)) (n : ℕ) :
    u (n+1)-u n = -u n * fac u d n * d n := by
  have e := congrArg (fun x => x * exp (-d n)) (eq n)
  dsimp only at e
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at e
  have := h n
  have := h (n+1)
  field_simp at e
  unfold fac
  rw [show -u n*((1-u (n+1))*phi (-d n))*d n =
    u n*(1-u (n+1))*(phi (-d n)* -d n) by ring,phi_mul]
  linarith only [e]

theorem diff_small {f : SeqR} {c : ℝ} (h : Lim (D f) c) :
    Lim (fun n => Z n*(f (n+1)-f n)) 0 := by
  refine adjust (negligible h 4) rfl fun n => ?_
  unfold Z V
  ring

theorem fac_expansion {R u d : SeqR} {a : ℝ}
    (h : Jet R u 0 a) (hd : Jet R d 0 0)
    (step : ∀ n, u (n+1)-u n = -u n * fac u d n * d n) :
    Jet R (fac u d) 1 (-a) := by
  have hu : Lim (fun n => u (n+1)) 0 := h.base.comp (tendsto_add_atTop_nat 1)
  have hp : Jet R (fun n => phi (-d n)) 1 0 := by
    have k : Lim (fun n => -d n) 0 := by simpa using hd.base.neg
    exact ⟨phi_limit k,phi_small k (by simpa using hd.term.neg)⟩
  have us : Jet R (fun n => u (n+1)) 0 a := by
    have j := (((h.term.mul ((const 1).sub hu)).mul hp.base).mul hd.base)
    refine ⟨hu,adjust (h.term.sub j) (by ring) fun n => ?_⟩
    simp only [sub_zero]
    have e := step n
    unfold fac at e
    linear_combination -R n * e
  exact (((Jet.fixed R 1).sub us).mul hp).map (by ring) (by ring) fun _ => rfl

end
end GeneralizedIntervalArithmetic.XorDrift
