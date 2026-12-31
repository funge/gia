import XorDrift

namespace GeneralizedIntervalArithmetic.XorMargins
open XorOrbit XorDrift XorHidden XorScaled XorGrowth XorTightRate
open Real (exp exp_pos)
open Filter Topology
noncomputable section

def x (n : ℕ) := (orbit n).x
def y (n : ℕ) := (orbit n).y
def z (n : ℕ) := (orbit n).z
def A (n : ℕ) := time n * (orbit n).A
def B (n : ℕ) := time n * (orbit n).B
def C (n : ℕ) := time n * (orbit n).C
def u (n : ℕ) := 1-(orbit n).a
def f (n : ℕ) := (orbit n).f
def g (n : ℕ) := (orbit n).g
def P (n : ℕ) := V n*u n
def Q (n : ℕ) := V n*f n
def G (n : ℕ) := V n*g n
def dg (n : ℕ) := db n+2*du n

theorem Al : Lim A 2 := XorReadout.first.2
theorem Bl : Lim B (9/2) := XorReadout.mixed.2
theorem Cl : Lim C (11/2) := XorReadout.last.2

theorem ve : Lim (fun n => V n/E n) 10 := by
  have h := (XorReadout.relative.pow 2).div bias_scale (by norm_num)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (v n / s n)^2 / (E n / s n^2) = _
  rw [div_pow,div_div_div_cancel_right₀ (pow_pos (s_pos n) _).ne']
  rfl

theorem vf : Lim (fun n => V n/F n) (16/9) := by
  refine adjust (ve.mul ratio) (by norm_num) fun n => ?_
  have : 0 < E n := exp_pos _
  rw [← mul_div_assoc,div_mul_cancel₀ _ this.ne']

theorem Pl : Lim P 10 := by
  refine adjust (ve.mul active) (by norm_num) fun n => ?_
  have e : E n * u n = (orbit n).a := odds _
  rw [← e,← mul_assoc,div_mul_cancel₀ _ (show 0 < E n from exp_pos _).ne']
  rfl

theorem Ql : Lim Q (16/9) := by
  refine adjust (vf.mul ((const 1).sub inactive)) (by norm_num) fun n => ?_
  have e : F n * f n = 1-(orbit n).f := by
    unfold F f State.f
    rw [← neg_sub,reciprocal]
  rw [← e,← mul_assoc,div_mul_cancel₀ _ (show 0 < F n from exp_pos _).ne']
  rfl

theorem Gsmall : Jet V G 0 0 := by
  apply Jet.zero _ Vt
  have h := (((vf.mul vf).mul ve).mul ((const 1).sub far)).div_atTop Vt
  refine h.congr' ?_
  filter_upwards [Vt.eventually (eventually_gt_atTop 0)] with n hn
  have e : (F n)^2*E n*g n = 1-(orbit n).g := by
    unfold F E g State.g
    rw [sq,← Real.exp_add,← Real.exp_add]
    rw [show (orbit n).w-(orbit n).b+((orbit n).w-(orbit n).b)+(orbit n).b =
      -((orbit n).b-2*(orbit n).w) by ring,reciprocal]
  rw [← e]
  unfold G
  have : 0 < E n := exp_pos _
  have : 0 < F n := exp_pos _
  field_simp
  ring

theorem uj : Jet V u 0 10 := Jet.zero Pl Vt
theorem fj : Jet V f 0 (16/9) := Jet.zero Ql Vt
theorem gj : Jet V g 0 0 := Jet.zero Gsmall.base Vt

def H (n : ℕ) := P n*(1-u n)*A n
def I (n : ℕ) := Q n*(1-f n)*B n
def J (n : ℕ) := G n*(1-g n)*C n

theorem Hl : Lim H 20 := by
  exact adjust ((Pl.mul ((const 1).sub uj.base)).mul Al) (by norm_num) fun _ => rfl
theorem Il : Lim I 8 := by
  exact adjust ((Ql.mul ((const 1).sub fj.base)).mul Bl) (by norm_num) fun _ => rfl
theorem Jj : Jet V J 0 0 := by
  apply Jet.zero _ Vt
  refine adjust ((Gsmall.term.mul ((const 1).sub gj.base)).mul Cl) (by ring) fun n => ?_
  unfold J
  ring

theorem db_eq (n : ℕ) : v n * (time n*db n) = H n - 2*I n + J n := by
  unfold H I J P Q G u f g V v A B C db State.db State.H State.I State.J
  ring
theorem du_eq (n : ℕ) : v n * (time n*du n) = 3*I n - H n - 2*J n := by
  unfold H I J P Q G u f g V v A B C du db State.db State.dw State.H State.I State.J
  ring

theorem bl : Lim (fun n => v n*(time n*db n)) 4 :=
  adjust ((Hl.sub (Il.const_mul 2)).add Jj.base) (by norm_num) fun n => (db_eq n).symm
theorem ul : Lim (fun n => v n*(time n*du n)) 4 :=
  adjust (((Il.const_mul 3).sub Hl).sub (Jj.base.const_mul 2)) (by norm_num) fun n => (du_eq n).symm
theorem gl : Lim (fun n => v n*(time n*dg n)) 12 :=
  adjust (bl.add (ul.const_mul 2)) (by norm_num) fun n => by unfold dg; ring

theorem dv_eq (n : ℕ) : D v n = (1-u n)*A n-2*f n*B n+g n*C n := by
  unfold D v u f g A B C
  rw [orbit]
  simp only [State.next,State.dv]
  ring

theorem vl : Lim (D v) 2 := by
  refine adjust (((((const 1).sub uj.base).mul Al).sub
    ((fj.base.const_mul 2).mul Bl)).add (gj.base.mul Cl)) (by norm_num) fun n => ?_
  exact (dv_eq n).symm

def lossV (n : ℕ) := P n*A n+2*Q n*B n-G n*C n
theorem lossVl : Lim lossV 36 :=
  adjust (((Pl.mul Al).add ((Ql.const_mul 2).mul Bl)).sub (Gsmall.base.mul Cl))
    (by norm_num) fun _ => rfl

theorem vel (n : ℕ) : V n*(D v n - A n) = -lossV n := by
  rw [dv_eq]
  unfold lossV P Q G
  ring

theorem slow_delta {d : SeqR} {c : ℝ} (h : Lim (fun n => v n*(time n*d n)) c) :
    Lim (fun n => time n*d n) 0 ∧ Jet V d 0 0 := by
  have k : Lim (fun n => time n*d n) 0 := by
    refine (h.div_atTop vt).congr' ?_
    filter_upwards [vt.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  refine ⟨k,Jet.zero ?_ Vt⟩
  refine adjust ((poly 2).mul k) (by norm_num) fun n => ?_
  have := time_pos n
  unfold V
  field_simp
  ring

def Step (r d : SeqR) := ∀ n, r (n+1)-r n = -r n*fac r d n*d n

private theorem odds_step {r d a : SeqR}
    (h : ∀ n, r n = 1/(1+exp (a n))) (e : ∀ n, a (n+1) = a n + d n) : Step r d := by
  apply logistic_step (fun n => by rw [h]; positivity)
  intro n
  rw [h,h,e,Real.exp_add]
  simp

theorem su : Step u db := by
  apply odds_step (a := fun n => (orbit n).b)
  · intro n
    unfold u State.a
    rw [XorOrbit.flip,err_formula]; ring
  · intro n; rw [orbit]; rfl

theorem sf : Step f du := by
  apply odds_step (a := fun n => (orbit n).w-(orbit n).b)
  · intro n
    rw [← err_formula,err,neg_sub]; rfl
  · intro n
    rw [orbit]
    simp only [State.next,du,db]
    ring

theorem sg : Step g dg := by
  apply odds_step (a := fun n => 2*(orbit n).w-(orbit n).b)
  · intro n
    rw [← err_formula,err,neg_sub]; rfl
  · intro n
    rw [orbit]
    simp only [State.next,dg,du,db]
    ring

def move (r d : SeqR) (n : ℕ) :=
  V n*r n*(D v n-fac r d n*(v n*(time n*d n)+(v (n+1)-v n)*(time n*d n)))

theorem move_eq {r d : SeqR} (st : Step r d) (n : ℕ) :
    V n * D (fun i => v i*r i) n = move r d n := by
  simp only [D,move]
  linear_combination V n * time n * v (n+1) * st n

theorem move_limit {r d : SeqR} {a b : ℝ} (hr : Jet V r 0 a)
    (hd : Lim (fun n => v n*(time n*d n)) b) (st : Step r d) :
    Lim (move r d) (a*(2-b)) := by
  obtain ⟨k,j⟩ := slow_delta hd
  have h := fac_expansion hr j st
  refine adjust (hr.term.mul (vl.sub (h.base.mul (hd.add ((small_step vl).mul k)))))
    (by ring) fun n => ?_
  unfold move
  ring

def X (n : ℕ) := -lossV n-move u db n
def Y (n : ℕ) := -move f du n
def T := move g dg

theorem Xl : Lim X (-16) :=
  adjust (lossVl.neg.sub (move_limit uj bl su)) (by norm_num) fun _ => rfl
theorem Yl : Lim Y (32/9) :=
  adjust (move_limit fj ul sf).neg (by norm_num) fun _ => rfl
theorem Tl : Lim T 0 :=
  adjust (move_limit gj gl sg) (by norm_num) fun _ => rfl

theorem dx (n : ℕ) : V n*(D x n-(2*A n-2*B n+C n)) = X n := by
  unfold X
  rw [← move_eq su,← vel]
  simp only [D,x,v,u,orbit,State.x,State.next,State.dc,A,B,C]
  ring

theorem dy (n : ℕ) : V n*(D y n-(-A n+3*B n-2*C n)) = Y n := by
  unfold Y
  rw [← move_eq sf]
  simp only [D,y,v,f,orbit,State.y,State.next,State.dc,State.dd,A,B,C]
  ring

theorem dz (n : ℕ) : V n*(D z n-(A n-4*B n+3*C n)) = T n := by
  unfold T
  rw [← move_eq sg]
  simp only [D,z,v,g,orbit,State.z,State.next,State.dc,State.dd,A,B,C]
  ring

end
end GeneralizedIntervalArithmetic.XorMargins
