import XorTailBounds

namespace GeneralizedIntervalArithmetic.XorTail.Frame
open XorPeak XorOrbit
noncomputable section

structure Region (p : Frame) : Prop where
  time : 100000 ≤ p.n
  large : 250 ≤ p.s.v
  fastU : p.U ∈ Set.Icc (-4:ℝ) 12
  fastW : p.W ∈ Set.Icc (-1:ℝ) 1
  lower : 1000*p.x^2 ≤ p.L
  upper : p.y ≤ 6
  hidden : p.kappa ∈ Set.Icc (0:ℝ) 90
  clock : p.rho ≤ 1
  window : Window p.x p.L p.H

-- Local arithmetic obligations only. No quantifier over iterates, no
-- hypothesis about a future loss or membership of the next frame.
structure Estimates (p : Frame) : Prop where
  readout : p.V ∈ Set.Icc (1998/1000:ℝ) (2002/1000)
  u : |p.s.v*p.du| ≤ 100
  uLo : p.U ≤ -4+1/4 → 1 ≤ p.s.v*p.du
  uHi : 12-1/4 ≤ p.U → p.s.v*p.du ≤ -1
  w : |p.s.v*p.dw| ≤ 100
  wLo : p.W ≤ -1+1/4 → 1 ≤ p.s.v*p.dw
  wHi : 1-1/4 ≤ p.W → p.s.v*p.dw ≤ -1
  slow : p.dL+4*p.L ∈ Set.Icc (280*p.x^2) (625*p.x^2)
  fast : |p.s.v^2*p.dK| ≤ 2000
  kLo : p.kappa ≤ 2 → 1000 ≤ p.s.v^2*p.dK
  kHi : 88 ≤ p.kappa → p.s.v^2*p.dK ≤ -1000
  cubic : |p.forcing + (p.corr p.s.x p.t0+2*p.corr p.s.y p.t1+p.corr p.s.z p.t2)
    - (8*p.L + 111200/81*p.x^2 - 2/9*p.L^2)| ≤ 8000*p.x^3

variable {p : Frame}

private theorem clock_bound {F h d : ℝ} (hh : h ∈ Set.Icc (0:ℝ) (1/1000))
    (lo : 1 ≤ F) (hi : F ≤ 1+h/50) (dr : d ≤ -1/4) :
    (1+h*d)*F^4 ≤ 1 := by
  have m : F ≤ 101/100 := by linarith [hh.2]
  have fp : 0 ≤ F := by linarith
  have a : F^2 ≤ 1+h/20 := by
    nlinarith [mul_le_mul_of_nonneg_right (show F-1 ≤ h/50 by linarith) (show 0 ≤ F+1 by linarith),
      mul_le_mul_of_nonneg_left m hh.1,hh.1]
  have b : F^4 ≤ 1+h/8 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg F) a 2, hh.1,
      mul_le_mul_of_nonneg_left hh.2 hh.1]
  have c := mul_le_mul_of_nonneg_left dr hh.1
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) lo 4
  linarith [mul_le_mul_of_nonneg_right c (show 0 ≤ F^4 by positivity),
    mul_le_mul_of_nonneg_left e hh.1,hh.1]

private theorem factors {x h V : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/250))
    (hh : h ∈ Set.Icc (0:ℝ) (1/1000)) (v : V ∈ Set.Icc (1998/1000:ℝ) (2002/1000)) :
    x*V ∈ Set.Icc (0:ℝ) (1/50) ∧
    2*V+h*x*V^2 ∈ Set.Icc (399/100:ℝ) (401/100) := by
  have vp : 0 ≤ V := by linarith [v.1]
  have m := mul_nonneg hh.1 hx.1
  have b : h*x ≤ 1/100000 := by
    linarith [mul_le_mul hh.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 1/1000)]
  have c : V^2 ≤ 9 := by nlinarith [v.2]
  refine ⟨⟨mul_nonneg hx.1 vp,?_⟩,?_,?_⟩
  · linarith [mul_le_mul hx.2 v.2 vp (by norm_num : (0:ℝ) ≤ 1/250)]
  · linarith [mul_nonneg m (sq_nonneg V),v.1]
  · linarith [mul_le_mul_of_nonneg_left c m,v.2]

private theorem drift_bound (hx : p.x ∈ Set.Icc (0:ℝ) (1/250))
    (hh : p.h ∈ Set.Icc (0:ℝ) (1/1000))
    (rate : p.R ∈ Set.Icc (399/100:ℝ) (401/100)) : p.drift ≤ -1/4 := by
  have h : 0 < 1+p.h := by linarith [hh.1]
  have s : √(1+p.h) ≤ 11/10 := by nlinarith [Real.sq_sqrt h.le,hh.2]
  have sp := Real.sqrt_pos.mpr h
  have l : 2/5 ≤ 1/(1+√(1+p.h)) := by
    rw [le_div_iff₀ (by positivity : 0 < 1+√(1+p.h))]
    linarith
  rw [drift,div_le_iff₀ sp]
  linarith [mul_le_mul hx.2 rate.2 (by linarith [rate.1]) (by norm_num : (0:ℝ) ≤ 1/250)]

private theorem drop_bounds (r : Region p) (est : Estimates p) (hv : 0 < p.s.v) :
    p.H-8*p.L-111200/81*p.x^2-8*(p.x*p.L) ≤ p.drop ∧
    p.drop ≤ p.H-8*p.L-111200/81*p.x^2+10*(p.x*p.L) := by
  have xp : 0 < p.x := by unfold x; positivity
  have lp : 0 < p.L := lt_of_lt_of_le (by positivity) r.lower
  have u : p.L ≤ p.x*6 := by rw [(normalize hv).2.2.1]; exact mul_le_mul_of_nonneg_left r.upper xp.le
  rw [drop_eq hv]
  constructor <;> linarith [(abs_le.mp est.cubic).1,(abs_le.mp est.cubic).2,
    mul_le_mul_of_nonneg_left r.lower xp.le,mul_le_mul_of_nonneg_left u lp.le,
    sq_nonneg p.L,mul_pos xp lp]

set_option maxHeartbeats 1600000 in
theorem preserve (r : Region p) (est : Estimates p) : p.next.S < p.S ∧ Region p.next := by
  have hn : 0 < p.n := by linarith [r.time]
  have hv : 0 < p.s.v := by linarith [r.large]
  have xp : 0 < p.x := by unfold x; positivity
  have hp : 0 < p.h := by unfold h; positivity
  have hx : p.x ∈ Set.Icc (0:ℝ) (1/250) :=
    ⟨xp.le,one_div_le_one_div_of_le (by norm_num) r.large⟩
  have hh : p.h ∈ Set.Icc (0:ℝ) (1/1000) :=
    ⟨hp.le,one_div_le_one_div_of_le (by norm_num) (by linarith [r.time])⟩
  obtain ⟨vv,hr⟩ := factors hx hh est.readout
  change p.R ∈ Set.Icc (399/100:ℝ) (401/100) at hr
  have fp : 1 ≤ p.F := by rw [F,mul_assoc]; linarith [mul_nonneg hp.le vv.1]
  have ft : p.F ≤ 1+p.h/50 := by
    rw [F,mul_assoc]
    linarith [mul_le_mul_of_nonneg_left vv.2 hp.le]
  have hf : p.F ∈ Set.Icc (1:ℝ) (101/100) := ⟨fp,by linarith [hh.2]⟩
  obtain ⟨v,f⟩ := ratio hn hv
  have inc : p.s.v ≤ p.next.s.v := by rw [v]; exact le_mul_of_one_le_right hv.le fp
  have inv : 0 < p.next.x ∧ p.next.x ≤ p.x :=
    ⟨one_div_pos.mpr (hv.trans_le inc),one_div_le_one_div_of_le hv inc⟩
  have grow : 1+39/10*p.h*p.x ≤ p.F^2 := by
    rw [f]
    linarith [mul_le_mul_of_nonneg_left hr.1 (mul_pos hp xp).le,mul_pos hp xp]
  have sq : p.F^2 ∈ Set.Icc (1:ℝ) (101/100) := by
    have e : p.F ≤ 1001/1000 := by linarith [hh.2]
    constructor <;> nlinarith
  obtain ⟨mu,mw,_,_,mk,mt⟩ := moves hn hv
  have sh := (changes hn hv).2.2.1
  have ve : p.s.v*p.F=p.s.v+p.h*p.V := by
    rw [← v]; exact congrArg (p.s.v+·) (increments hn hv).1
  obtain ⟨dl,lp,y',l'⟩ := slow r.large (vx hv) hh fp (by linarith [est.readout.2] : p.V ≤ 3)
    r.lower r.upper est.slow sh ve grow
  rw [← v] at l' y'
  have low : 1000*p.next.x^2 ≤ p.next.L := by
    have w := mul_le_mul_of_nonneg_right l' (sq_nonneg p.next.x)
    have t : p.next.s.v^2*p.next.L*p.next.x^2=p.next.L := by
      rw [mul_right_comm,← mul_pow,vx (hv.trans_le inc),one_pow,one_mul]
    rwa [t] at w
  obtain ⟨ds,dh⟩ := loss hn hv
  have a : p.next.S < p.S ∧ Window p.next.x p.next.L p.next.H :=
    barrier_step xp hx.2 inv r.lower lp ⟨hp,by linarith [hh.2]⟩ sq hr dl
      (drop_bounds r est hv) dh ds r.window
  have bias (z : ℝ) (hz : |z| ≤ 12) : |p.V*p.x*z| ≤ 1 := by
    rw [mul_comm p.V,abs_mul,abs_of_nonneg vv.1]
    linarith [mul_le_mul_of_nonneg_left hz vv.1,vv.2]
  refine ⟨a.1,⟨?_,r.large.trans inc,?_,?_,low,y',?_,?_,a.2⟩⟩
  · change 100000 ≤ p.n+1
    linarith [r.time]
  · exact axis r.fastU hh hf (bias _ (abs_le.mpr ⟨by linarith [r.fastU.1],r.fastU.2⟩))
      mu est.u est.uLo est.uHi
  · exact axis r.fastW hh hf (bias _ (abs_le.mpr
      ⟨by linarith [r.fastW.1],by linarith [r.fastW.2]⟩)) mw est.w est.wLo est.wHi
  · rw [mul_assoc p.h] at mk
    exact fast r.hidden hx hh sq hr mk est.fast est.kLo est.kHi
  · rw [mt]
    have pos : 0 ≤ p.rho := by unfold rho Frame.r; positivity
    exact (mul_le_of_le_one_right pos (clock_bound hh fp ft (drift_bound hx hh hr))).trans r.clock

end
end GeneralizedIntervalArithmetic.XorTail.Frame
