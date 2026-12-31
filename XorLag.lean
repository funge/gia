import XorRows

namespace GeneralizedIntervalArithmetic.XorLag
open XorDrift XorRows XorMargins XorHidden XorTightRate
open Real (exp exp_pos)
open Filter Topology
noncomputable section

-- Work in the readout coordinate v. This absorbs the constant offset in
-- 2 log t and keeps the cancellation between the two hidden scales exact.
def K₁ (n : ℕ) := (1-u n)*(1-u n)*A n
def M₁ (n : ℕ) := (1-f n)*(1-f n)*B n
def N₁ (n : ℕ) := F n*g n*(1-g n)*C n
def R : ℝ := 8/45
def gap (n : ℕ) := E n - R*F n

theorem vj : Jet V (D v) 2 (-244/9) := by
  refine ⟨vl,adjust (Aj.term.sub lossVl) (by norm_num) fun n => ?_⟩
  linear_combination -vel n

private theorem kj : Jet V K₁ 2 (-280/9) := by
  have a := (Jet.fixed V 1).sub uj
  exact ((a.mul a).mul Aj).map (by norm_num) (by norm_num) fun _ => rfl
private theorem mj : Jet V M₁ (9/2) (-160/9) := by
  have b := (Jet.fixed V 1).sub fj
  exact ((b.mul b).mul Bj).map (by norm_num) (by norm_num) fun _ => rfl
private theorem nj : Jet V N₁ 0 0 := by
  apply Jet.zero _ Vt
  have h := (vf.inv₀ (by norm_num)).mul Jj.term
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Vt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [N₁,J,G,Pi.inv_apply]
  field_simp
  ring

private theorem eh (n : ℕ) : E n*H n = V n*K₁ n := by
  have e : E n * u n = 1-u n := by
    rw [show 1-u n = (XorOrbit.orbit n).a by unfold u; ring]; exact odds _
  unfold H P K₁
  linear_combination V n*(1-u n)*A n * e
private theorem fi (n : ℕ) : F n*I n = V n*M₁ n := by
  have e : F n * f n = 1-f n := by
    unfold F f XorOrbit.State.f
    rw [← neg_sub,reciprocal]
  unfold I Q M₁
  linear_combination V n*(1-f n)*B n * e
private theorem fj' (n : ℕ) : F n*J n = V n*N₁ n := by unfold J G N₁; ring

private theorem de (n : ℕ) :
    v n*D E n = phi (db n)*(E n*(H n-2*I n+J n)) := by
  rw [← db_eq,D,stepE]
  linear_combination -v n*time n*E n*phi_mul (db n)
private theorem df (n : ℕ) :
    v n*D F n = phi (du n)*(F n*(3*I n-H n-2*J n)) := by
  rw [← du_eq,D,stepF]
  linear_combination -v n*time n*F n*phi_mul (du n)

private theorem pb : Jet V (fun n => phi (db n)) 1 0 := by
  have h := (slow_delta bl).2
  exact ⟨phi_limit h.base,phi_small h.base (by simpa using h.term)⟩

private theorem pu : Jet V (fun n => phi (du n)) 1 0 := by
  have h := (slow_delta ul).2
  exact ⟨phi_limit h.base,phi_small h.base (by simpa using h.term)⟩

def damping (n : ℕ) := phi (db n)*(2*I n-J n)+phi (du n)*H n
def source (n : ℕ) := phi (db n)*(K₁ n-R*(2*M₁ n-N₁ n))
def sink (n : ℕ) := phi (du n)*(R*(3*M₁ n-2*N₁ n)-K₁ n)

private theorem src : Jet V source (2/5) (-280/9+R*(320/9)) :=
  (pb.mul (kj.sub (((mj.smul 2).sub nj).smul R))).map
    (by unfold R; norm_num) (by ring) fun _ => rfl

private theorem snk : Jet V sink (2/5) (R*(-480/9)+280/9) :=
  (pu.mul ((((mj.smul 3).sub (nj.smul 2)).smul R).sub kj)).map
    (by unfold R; norm_num) (by ring) fun _ => rfl

-- The mismatch between E and (8/45)F has a strictly restoring drift.
theorem mismatch : Lim gap (-940/729) := by
  have damp : Lim damping 36 := by
    refine adjust ((pb.base.mul ((Il.const_mul 2).sub Jj.base)).add (pu.base.mul Hl))
      (by norm_num) fun _ => rfl
  apply track ltTop (vt.eventually (eventually_ge_atTop 1)) slow damp (by norm_num)
  refine adjust (src.term.sub snk.term) (by unfold R; norm_num) fun n => ?_
  have e : v n*D gap n = v n*D E n-R*(v n*D F n) := by simp only [gap,D]; ring
  rw [e,de,df]
  unfold source sink gap damping
  linear_combination -(phi (db n)+phi (du n))*eh n +
    (2*phi (db n)+3*phi (du n))*R*fi n - (phi (db n)+2*phi (du n))*R*fj' n

theorem lagE : Lim (fun n => (E n - V n/10)/ell n) (2302/3645) := by
  apply integrate (f := fun n => E n-V n/10)
  have h := (src.term.sub (vj.term.div_const 5)).sub
    ((pb.base.mul ((Il.const_mul 2).sub Jj.base)).mul mismatch)
  have j := ((negligible vl 1).mul vl).div_const 10
  refine adjust (h.sub j) (by unfold R; norm_num) fun n => ?_
  have e : v n*D (fun n => E n-V n/10) n = v n*D E n-v n*D V n/10 := by
    simp only [D]; ring
  rw [e,de]
  unfold source gap
  have t : v n*D V n = 2*V n*D v n+v n*(v (n+1)-v n)*D v n := by
    simp only [D,V]; ring
  rw [t]
  linear_combination -phi (db n)*eh n + 2*phi (db n)*R*fi n - phi (db n)*R*fj' n

theorem lagF : Lim (fun n => (F n - 9/16*V n)/ell n) (1151/324) := by
  refine adjust ((lagE.sub (mismatch.div_atTop ltTop)).const_mul (45/8)) (by norm_num) fun n => ?_
  unfold gap R
  ring

theorem pj : Jet W P 10 (-46040/729) := by
  refine ⟨Pl,adjust (((lagE.add ((const 1).div_atTop ltTop)).mul Pl).const_mul (-10))
    (by norm_num) fun n => ?_⟩
  have e : (E n+1)*P n = V n := by
    have eq : E n * u n = 1-u n := by
      rw [show 1-u n = (XorOrbit.orbit n).a by unfold u; ring]; exact odds _
    unfold P
    linear_combination V n*eq
  unfold W
  linear_combination -10 / ell n * e

theorem qj : Jet W Q (16/9) (-73664/6561) := by
  refine ⟨Ql,adjust (((lagF.add ((const 1).div_atTop ltTop)).mul Ql).const_mul (-16/9))
    (by norm_num) fun n => ?_⟩
  have e : (F n+1)*Q n = V n := by
    have eq : F n * f n = 1-f n := by
      unfold F f XorOrbit.State.f
      rw [← neg_sub,reciprocal]
    unfold Q
    linear_combination V n*eq
  unfold W
  linear_combination (-16/9) / ell n * e

end
end GeneralizedIntervalArithmetic.XorLag
