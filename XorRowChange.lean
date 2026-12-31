import XorCorrection

namespace GeneralizedIntervalArithmetic.XorRowChange
open XorDrift XorRows XorMargins XorForcing XorGrowth XorScaled XorTightRate XorTracking
open Filter Topology
noncomputable section

-- The second application of the stability lemma needs only v / ℓ
-- times the old row deviations, where ℓ = log log t.
def boost (n : ℕ) := v n / ell n
def rate (n : ℕ) := v n * W n

theorem ellTop : Tendsto (fun n => ell (n+1)) atTop atTop :=
  ltTop.comp (tendsto_add_atTop_nat 1)

theorem ell_small : Lim (fun n => ell n / v n) 0 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ltTop
  refine adjust (h.mul (XorReadout.relative.inv₀ (by norm_num))) (by ring) fun n => ?_
  change ell n ^ 1 * Real.exp (-ell n) * (v n/s n)⁻¹ = _
  rw [pow_one,Real.exp_neg,show Real.exp (ell n) = s n from Real.exp_log (s_pos n),inv_div]
  have := s_pos n
  rw [← div_eq_mul_inv,← mul_div_assoc,div_mul_cancel₀ _ this.ne']

theorem dboost : Lim (D boost) 0 := by
  have h := (vl.div_atTop ellTop).sub ((slow.div_atTop ltTop).div_atTop ellTop)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ltTop.eventually (eventually_gt_atTop 0),
    ellTop.eventually (eventually_gt_atTop 0)] with n he hn
  change 0 < ell (n+1) at hn
  simp only [boost,D]
  field_simp
  ring

theorem dV : Lim (fun n => D V n / v n) 4 := by
  have h := vl.mul (((small_step vl).div_atTop vt).add_const 2)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [D,V]
  field_simp
  ring

theorem boost_order {a : SeqR} {b c : ℝ} (h : Jet W a b c) :
    Lim (fun n => boost n*(a n-b)) 0 := by
  refine (h.term.div_atTop vt).congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0)] with n hn he
  unfold W V boost
  field_simp
  ring

theorem slow_error {a : SeqR} {c : ℝ} (h : Lim (fun n => Z n*a n) c) :
    Lim (fun n => rate n*a n) 0 := by
  refine ((h.div_atTop vt).div_atTop ltTop).congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0)] with n hn he
  unfold rate W Z V
  field_simp
  ring

theorem fine_error {a : SeqR} (h : Jet sixth a 0 0) :
    Lim (fun n => rate n*(V n*a n)) 0 := by
  refine ((h.term.div_atTop vt).div_atTop ltTop).congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0)] with n hn he
  simp only [rate,W,V,sixth,sub_zero]
  field_simp
  ring

def liftRow (f : SeqR) (n : ℕ) := boost n * f n

private theorem gx :
    Lim (fun n => liftRow (drift x) n-(2*liftRow i n-2*liftRow j n+liftRow l n)) 0 := by
  have h := (((boost_order xj).add ((slow_error rx.gap.term).const_mul 2)).sub
    ((slow_error ry.gap.term).const_mul 2)).add (slow_error rz.gap.term)
  refine adjust h (by norm_num) fun n => ?_
  simp only [liftRow,drift,i,j,l,dev,rate,W,V,boost]
  have e := dx n
  unfold V at e
  linear_combination -(v n / ell n) * e

private theorem gy :
    Lim (fun n => liftRow (drift y) n-(-liftRow i n+3*liftRow j n-2*liftRow l n)) 0 := by
  have h := (((boost_order yj).sub (slow_error rx.gap.term)).add
    ((slow_error ry.gap.term).const_mul 3)).sub ((slow_error rz.gap.term).const_mul 2)
  refine adjust h (by norm_num) fun n => ?_
  simp only [liftRow,drift,i,j,l,dev,rate,W,V,boost]
  have e := dy n
  unfold V at e
  linear_combination -(v n / ell n) * e

private theorem gz :
    Lim (fun n => liftRow (drift z) n-(liftRow i n-4*liftRow j n+3*liftRow l n)) 0 := by
  have h := (((boost_order tj).add (slow_error rx.gap.term)).sub
    ((slow_error ry.gap.term).const_mul 4)).add ((slow_error rz.gap.term).const_mul 3)
  refine adjust h (by norm_num) fun n => ?_
  simp only [liftRow,drift,i,j,l,dev,rate,W,V,boost]
  have e := dz n
  unfold V at e
  linear_combination -(v n / ell n) * e

private theorem evolve {p a : SeqR} {c k : ℝ} (row : Row p a c) (d : Lim (dev p c k) 0) :
    Lim (fun n => D (liftRow (dev p c k)) n + 2*m p n*liftRow (drift p) n) 0 := by
  have dn : Lim (fun n => dev p c k (n+1)) 0 := d.comp (tendsto_add_atTop_nat 1)
  have q : Lim (fun n => V n*(m p (n+1)-c)) k := by
    have h := (dn.add_const k).div nextV one_ne_zero
    rw [zero_add,div_one] at h
    refine h.congr' ?_
    filter_upwards [Vt.eventually (eventually_gt_atTop 0),
      (Vt.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)] with n hn hp
    change 0 < V (n+1) at hp
    simp only [dev,Pi.div_apply,sub_add_cancel]
    field_simp
    ring
  have h := ((dboost.mul dn).add ((dV.div_atTop ltTop).mul q)).add (slow_error row.rem.term)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [vt.eventually (eventually_gt_atTop 0),ltTop.eventually (eventually_gt_atTop 0),
    ellTop.eventually (eventually_gt_atTop 0)] with n hn he hp
  change 0 < ell (n+1) at hp
  simp only [dev,residual,rate,W,drift,liftRow,D,boost,V]
  field_simp
  ring

private theorem push {p a r : SeqR} {c k w d : ℝ} {s : ℕ → ℕ}
    (row : Row p a c) (e : Lim (dev p c k) 0) (hs : Tendsto s atTop atTop) (hr : Lim r w)
    (hm : Along s r (liftRow (drift p)) d) :
    Along s r (D (liftRow (dev p c k))) (-2*c*d) := by
  refine adjust ((hr.mul ((evolve row e).comp hs)).sub
    (((row.val.comp hs).mul hm).const_mul 2)) (by ring) fun n => ?_
  simp only [Function.comp_apply]
  ring

theorem settled_again :
    Lim (liftRow i) 0 ∧ Lim (liftRow j) 0 ∧ Lim (liftRow l) 0 := by
  apply stable
  intro s hs r w a b c hr ha hb hc
  constructor
  · have h : Along s r (liftRow (drift x)) (2*a-2*b+c) := by
      refine adjust ((hr.mul (gx.comp hs)).add (((ha.const_mul 2).sub
        (hb.const_mul 2)).add hc)) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push rx settled.1 hs hr h) (by ring) fun _ => rfl
  constructor
  · have h : Along s r (liftRow (drift y)) (-a+3*b-2*c) := by
      refine adjust ((hr.mul (gy.comp hs)).add ((ha.neg.add
        (hb.const_mul 3)).sub (hc.const_mul 2))) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push ry settled.2.1 hs hr h) (by ring) fun _ => rfl
  · have h : Along s r (liftRow (drift z)) (a-4*b+3*c) := by
      refine adjust ((hr.mul (gz.comp hs)).add ((ha.sub
        (hb.const_mul 4)).add (hc.const_mul 3))) (by ring) fun n => ?_
      simp only [Function.comp_apply]
      ring
    exact adjust (push rz settled.2.2 hs hr h) (by ring) fun _ => rfl

structure Flat (p a : SeqR) (c : ℝ) : Prop where
  change : Lim (fun n => rate n * D (m p) n) 0
  remainder : Lim (fun n => rate n * (V n * error p a c n)) 0

private theorem flat {p a : SeqR} {c k : ℝ} (row : Row p a c)
    (d : Lim (dev p c k) 0) (h : Lim (liftRow (drift p)) 0) : Flat p a c := by
  constructor
  · refine adjust ((slow_error row.rem.term).sub ((row.val.mul h).const_mul 2))
      (by ring) fun n => ?_
    unfold residual liftRow drift rate W boost V
    ring
  · refine adjust (((fine_error row.remSix).sub (fine_error row.gapSix)).sub
      ((((massJet row d).1.term).mul h).const_mul 2)) (by ring) fun n => ?_
    unfold error liftRow drift rate W boost V
    ring

theorem first : Flat x A 2 := by
  obtain ⟨a,b,c⟩ := settled_again
  exact flat rx settled.1 (adjust (gx.add (((a.const_mul 2).sub
    (b.const_mul 2)).add c)) (by ring) fun n => by ring)

theorem mixed : Flat y B (9/2) := by
  obtain ⟨a,b,c⟩ := settled_again
  exact flat ry settled.2.1 (adjust (gy.add ((a.neg.add
    (b.const_mul 3)).sub (c.const_mul 2))) (by ring) fun n => by ring)

theorem last : Flat z C (11/2) := by
  obtain ⟨a,b,c⟩ := settled_again
  exact flat rz settled.2.2 (adjust (gz.add ((a.sub
    (b.const_mul 4)).add (c.const_mul 3))) (by ring) fun n => by ring)

end
end GeneralizedIntervalArithmetic.XorRowChange
