import XorMargins
import XorTracking

namespace GeneralizedIntervalArithmetic.XorRows
open XorDrift XorMargins XorOrbit XorScaled XorGrowth XorTightRate XorTracking
open Real (exp exp_pos)
open Filter Topology
noncomputable section

def m (p : SeqR) (n : ℕ) := time n * err (p n)^2 / 2
def residual (p : SeqR) (n : ℕ) := D (m p) n + 2*m p n*(D p n-1/2)

-- Two additional powers of v keep the discrete error negligible even
-- on the finer scale used for the one-step change of the summed loss.
def sixth (n : ℕ) := v n ^ 6
theorem sixth_top : Tendsto sixth atTop atTop :=
  (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp vt

private theorem lower_order {f : SeqR} (h : Jet sixth f 0 0) : Jet Z f 0 0 := by
  refine ⟨h.base,(h.term.div_atTop Vt).congr' ?_⟩
  filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [sixth,Z,V]
  field_simp
  ring

structure Row (p a : SeqR) (c : ℝ) : Prop where
  val : Lim (m p) c
  gapSix : Jet sixth (fun n => a n-m p n) 0 0
  remSix : Jet sixth (residual p) 0 0

theorem Row.gap {p a : SeqR} {c : ℝ} (h : Row p a c) :
    Jet Z (fun n => a n-m p n) 0 0 := lower_order h.gapSix
theorem Row.rem {p a : SeqR} {c : ℝ} (h : Row p a c) :
    Jet Z (residual p) 0 0 := lower_order h.remSix

private theorem row {p a : SeqR} {c : ℝ} (e : ∀ n, a n = time n * mass (p n))
    (h : Lim a c) (hd : Lim (D p) (1/2)) : Row p a c := by
  let r := fun n => err (p n)
  let d := fun n => p (n+1)-p n
  have rp (n : ℕ) : 0 < r n := by unfold r; rw [err_formula]; positivity
  have rl : Lim r 0 := by
    have top : Tendsto p atTop atTop := by
      apply tendsto_atTop.2
      intro y
      have z := XorDrift.reject (f := fun n => y-p n) (w := fun _ => 1) s_top
        (Eventually.of_forall fun _ => zero_lt_one) (by simpa using logs : Lim (fun n => 1*D s n) 1)
        (by norm_num : (0:ℝ)<1/4) (by
          filter_upwards [hd.eventually_const_lt (by norm_num : (1:ℝ)/4 < 1/2)] with n hn _
          simp only [D] at hn ⊢
          linarith)
      exact z.mono fun _ hn => (sub_neg.mp hn).le
    simp only [r,err_formula]
    exact (const 1).div_atTop (tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp top))
  have ml : Lim (m p) c := by
    have k := h.div ((const 1).sub rl) (by norm_num)
    norm_num at k
    refine k.congr' (Eventually.of_forall fun n => ?_)
    have hu : 0 < 1-r n := sub_pos.mpr (LogisticModelInference.sigmoid_range _).2
    simp only [Pi.div_apply,e,mass,m,r]
    unfold r at hu
    field_simp
    ring
  have small : Jet sixth r 0 0 := by
    apply Jet.zero _ sixth_top
    have l : Lim (fun n => (sixth n*r n)^2) 0 := by
      refine adjust (((poly 12).mul ml).const_mul 2) (by ring) fun n => ?_
      have := time_pos n
      unfold m sixth r
      field_simp
      ring
    have t := l.sqrt
    rw [Real.sqrt_zero] at t
    exact t.congr' (Eventually.of_forall fun n => Real.sqrt_sq (mul_nonneg (show 0 ≤ sixth n by unfold sixth; positivity) (rp n).le))
  have dj : Jet sixth d 0 0 := Jet.zero (negligible hd 6) sixth_top
  have st : Step r d := by
    apply logistic_step rp
    intro n
    simp only [r,d,err_formula,one_div,inv_inv,add_sub_cancel_left]
    rw [← Real.exp_add]
    ring_nf
  have k : Jet sixth (fac r d) 1 0 := by simpa using fac_expansion small dj st
  let q := fun n => 1-fac r d n*d n
  have qj : Jet sixth q 1 0 := ((Jet.fixed sixth 1).sub (k.mul dj)).map (by ring) (by ring) fun _ => rfl
  have l := ((Jet.fixed sixth 1).add qj).mul k
  refine ⟨ml,Jet.zero ?_ sixth_top,Jet.zero ?_ sixth_top⟩
  · refine adjust (ml.mul small.term).neg (by ring) fun n => ?_
    simp only [e,r,mass,m]
    ring
  · refine adjust (ml.mul (((qj.mul qj).term).sub (l.term.mul hd))) (by ring) fun n => ?_
    have eq : r (n+1) = r n * q n := by unfold q; linarith only [st n]
    have et : time (n+1) = time n+1 := by unfold time; push_cast; ring
    simp only [residual,D,m,et]
    unfold r at eq
    rw [eq]
    unfold q d
    ring

private theorem liftD {p f : SeqR} {a b : ℝ} (h : Lim f a)
    (k : Lim (fun n => V n*(D p n-f n)) b) : Lim (D p) a := by
  have j := (Jet.zero k Vt).base
  exact adjust (j.add h) (by ring) fun n => by ring

theorem rx : Row x A 2 := by
  apply row (fun _ => rfl) Al
  apply liftD (f := fun n => 2*A n-2*B n+C n) (b := -16)
  · exact adjust (((Al.const_mul 2).sub (Bl.const_mul 2)).add Cl) (by norm_num) fun _ => rfl
  · exact adjust Xl rfl fun n => (dx n).symm

theorem ry : Row y B (9/2) := by
  apply row (fun _ => rfl) Bl
  apply liftD (f := fun n => -A n+3*B n-2*C n) (b := 32/9)
  · exact adjust ((Al.neg.add (Bl.const_mul 3)).sub (Cl.const_mul 2)) (by norm_num) fun _ => rfl
  · exact adjust Yl rfl fun n => (dy n).symm

theorem rz : Row z C (11/2) := by
  apply row (fun _ => rfl) Cl
  apply liftD (f := fun n => A n-4*B n+3*C n) (b := 0)
  · exact adjust ((Al.sub (Bl.const_mul 4)).add (Cl.const_mul 3)) (by norm_num) fun _ => rfl
  · exact adjust Tl rfl fun n => (dz n).symm

def dev (p : SeqR) (c k : ℝ) (n : ℕ) := V n*(m p n-c)-k
def i := dev x 2 (80/9)
def j := dev y (9/2) (-16/9)
def l := dev z (11/2) (-16/3)

def drift (p : SeqR) (n : ℕ) := V n*(D p n-1/2)

theorem ex : Lim (fun n => drift x n-(2*i n-2*j n+l n)) 0 := by
  refine adjust ((((Xl.add_const 16).add (rx.gap.weaken.term.const_mul 2)).sub
    (ry.gap.weaken.term.const_mul 2)).add rz.gap.weaken.term) (by norm_num) fun n => ?_
  simp only [drift,i,j,l,dev]
  linear_combination -dx n

theorem ey : Lim (fun n => drift y n-(-i n+3*j n-2*l n)) 0 := by
  refine adjust ((((Yl.sub_const (32/9)).sub rx.gap.weaken.term).add
    (ry.gap.weaken.term.const_mul 3)).sub (rz.gap.weaken.term.const_mul 2)) (by norm_num) fun n => ?_
  simp only [drift,i,j,l,dev]
  linear_combination -dy n

theorem ez : Lim (fun n => drift z n-(i n-4*j n+3*l n)) 0 := by
  refine adjust (((Tl.add rx.gap.weaken.term).sub
    (ry.gap.weaken.term.const_mul 4)).add (rz.gap.weaken.term.const_mul 3)) (by norm_num) fun n => ?_
  simp only [drift,i,j,l,dev]
  linear_combination -dz n

theorem relativeV : Lim (fun n => D V n / V n) 0 := by
  have t := ((small_step vl).div_atTop vt).add_const 2
  have k := (vl.div_atTop vt).mul t
  rw [zero_mul] at k
  refine k.congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [D,V]
  field_simp
  ring

theorem nextV : Lim (fun n => V (n+1) / V n) 1 := by
  have h := (relativeV.div_atTop time_top).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [Vt.eventually (eventually_gt_atTop 0)] with n hn
  have := time_pos n
  simp only [D]
  field_simp
  ring

private theorem push {p a r : SeqR} {c k b w d : ℝ} {s : ℕ → ℕ}
    (row : Row p a c) (hs : Tendsto s atTop atTop) (hr : Lim r w)
    (hd : Along s r (dev p c k) b) (hm : Along s r (drift p) d) :
    Along s r (D (dev p c k)) (-2*c*d) := by
  have u := ((row.rem.weaken.term.comp hs).mul hr).sub
    (((row.val.comp hs).mul hm).const_mul 2)
  have h := ((nextV.comp hs).mul u).add ((relativeV.comp hs).mul (hd.add (hr.mul_const k)))
  rw [show 1 * (0 * w - 2 * (c * d)) + 0 * (b + w * k) = -2*c*d by ring] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (Vt.eventually (eventually_gt_atTop 0))] with n hn
  simp only [Function.comp_apply,residual,drift,D,dev]
  field_simp
  ring

theorem settled : Lim i 0 ∧ Lim j 0 ∧ Lim l 0 := by
  apply stable
  intro s hs r w a b c hr ha hb hc
  constructor
  · have h : Along s r (drift x) (2*a-2*b+c) := by
      refine adjust ((hr.mul (ex.comp hs)).add (((ha.const_mul 2).sub
        (hb.const_mul 2)).add hc)) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push rx hs hr ha h) (by ring) fun _ => rfl
  constructor
  · have h : Along s r (drift y) (-a+3*b-2*c) := by
      refine adjust ((hr.mul (ey.comp hs)).add ((ha.neg.add
        (hb.const_mul 3)).sub (hc.const_mul 2))) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push ry hs hr hb h) (by ring) fun _ => rfl
  · have h : Along s r (drift z) (a-4*b+3*c) := by
      refine adjust ((hr.mul (ez.comp hs)).add ((ha.sub
        (hb.const_mul 4)).add (hc.const_mul 3))) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push rz hs hr hc h) (by ring) fun _ => rfl

theorem massJet {p a : SeqR} {c k : ℝ} (h : Row p a c) (d : Lim (dev p c k) 0) :
    Jet V (m p) c k ∧ Jet V a c k := by
  have q : Jet V (m p) c k :=
    ⟨h.val,adjust (d.add_const k) (by ring) fun n => by unfold dev; ring⟩
  exact ⟨q,(q.add h.gap.weaken).map (by ring) (by ring) fun n => by ring⟩

theorem Aj : Jet V A 2 (80/9) := (massJet rx settled.1).2
theorem Bj : Jet V B (9/2) (-16/9) := (massJet ry settled.2.1).2
theorem Cj : Jet V C (11/2) (-16/3) := (massJet rz settled.2.2).2

end
end GeneralizedIntervalArithmetic.XorRows
