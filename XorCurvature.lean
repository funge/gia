import XorBlockSlope

namespace GeneralizedIntervalArithmetic.XorQuadratic
open XorGrid (I Enc scale pt add sub mul plus minus times half halve)
open XorFast (Q act act_sound)
open LogisticModelInference (sigmoid)
open SigmoidBackprop (slope sigmoid_deriv)

def curvature (y : ℝ) := slope y * ((1-y)-y)

private theorem second (x : ℝ) :
    HasDerivAt (fun t => slope (sigmoid t)) (curvature (sigmoid x)) x := by
  have d := sigmoid_deriv x
  convert d.mul (d.const_sub 1) using 1
  unfold curvature SigmoidBackprop.slope
  ring

-- Differentiate the first-order Taylor approximation with a moving
-- center. Cauchy's mean value theorem removes the common factor 1-t.
theorem taylor (c h : ℝ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, sigmoid (c+h) = sigmoid c + slope (sigmoid c)*h +
      1/2 * curvature (sigmoid (c+t*h))*h*h := by
  let f := fun t => sigmoid (c+t*h) + slope (sigmoid (c+t*h))*((1-t)*h)
  let g := fun t : ℝ => t - t*t/2
  have df (t : ℝ) : HasDerivAt f (curvature (sigmoid (c+t*h))*h*((1-t)*h)) t := by
    have d := ((hasDerivAt_id' t).mul_const h).const_add c
    have a := (sigmoid_deriv _).comp t d
    have b := (second _).comp t d
    convert a.add (b.mul (((hasDerivAt_id' t).const_sub 1).mul_const h)) using 1
    simp only [Function.comp_apply]
    ring
  have dg (t : ℝ) : HasDerivAt g (1-t) t := by
    have d := hasDerivAt_id' t
    convert d.sub ((d.mul d).div_const 2) using 1
    ring
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (df t).continuousAt).continuousOn
    (fun t _ => df t) g _
    (continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt).continuousOn
    (fun t _ => dg t)
  refine ⟨t,ht,?_⟩
  simp only [g,f,zero_mul,add_zero,one_mul,sub_zero,sub_self,mul_zero] at e
  apply mul_right_cancel₀ (sub_pos.mpr ht.2).ne'
  linear_combination -e

/-- A polynomial with interval coefficients on signed offsets of magnitude at most ⌊n/2⌋.
The constant interval can absorb the residual of a fitted word path. -/
structure Form (n : ℕ) where
  base : I
  rate : I
  quad : I

namespace Form
variable {n : ℕ}
def span (n : ℕ) : I :=
  let m : ℤ := (n/2*scale Q:ℕ)
  (-m,m)

def sec (a : Form n) := add a.rate (mul Q (span n) a.quad)
def range (a : Form n) := add a.base (mul Q (span n) a.sec)

instance : Add (Form n) := ⟨fun a b =>
  ⟨add a.base b.base,add a.rate b.rate,add a.quad b.quad⟩⟩
instance : Sub (Form n) := ⟨fun a b =>
  ⟨sub a.base b.base,sub a.rate b.rate,sub a.quad b.quad⟩⟩
instance : Mul (Form n) := ⟨fun a b =>
  ⟨mul Q a.base b.base,add (mul Q a.base b.rate) (mul Q b.base a.rate),
   add (add (mul Q a.base b.quad) (mul Q b.base a.quad)) (mul Q a.sec b.sec)⟩⟩

def literal (z : ℤ) : Form n := ⟨pt z,pt 0,pt 0⟩
def activate (a : Form n) : Form n :=
  let y := act Q a.base
  let d := XorGrid.slope Q y
  let w := act Q a.range
  let e := half (mul Q (XorGrid.slope Q w) (sub (sub (pt (scale Q)) w) w))
  ⟨y,mul Q d a.rate,add (mul Q d a.quad) (mul Q e (mul Q a.sec a.sec))⟩

def Holds (j : ℤ) (a : Form n) (x : ℝ) : Prop :=
  Enc Q (span n) j ∧ ∃ c d e : ℝ, Enc Q a.base c ∧ Enc Q a.rate d ∧
    Enc Q a.quad e ∧ x = c + j*(d+j*e)

namespace Holds
variable {j : ℤ} {a b : Form n} {x y : ℝ}

theorem constant (hj : Enc Q (span n) j) {z : ℤ} (h : Enc Q (pt z) x) :
    Holds j (literal z : Form n) x :=
  ⟨hj,x,0,0,h,by simp [literal,Enc,pt],by simp [literal,Enc,pt],by ring⟩

theorem sum (h : Holds j a x) (k : Holds j b y) : Holds j (a+b) (x+y) := by
  obtain ⟨t,c,d,e,u,v,w,rfl⟩ := h
  obtain ⟨_,C,D,E,U,V,W,rfl⟩ := k
  exact ⟨t,c+C,d+D,e+E,plus u U,plus v V,plus w W,by ring⟩

theorem diff (h : Holds j a x) (k : Holds j b y) : Holds j (a-b) (x-y) := by
  obtain ⟨t,c,d,e,u,v,w,rfl⟩ := h
  obtain ⟨_,C,D,E,U,V,W,rfl⟩ := k
  exact ⟨t,c-C,d-D,e-E,minus u U,minus v V,minus w W,by ring⟩

theorem prod (h : Holds j a x) (k : Holds j b y) : Holds j (a*b) (x*y) := by
  obtain ⟨t,c,d,e,u,v,w,rfl⟩ := h
  obtain ⟨_,C,D,E,U,V,W,rfl⟩ := k
  exact ⟨t,c*C,c*D+C*d,c*E+C*e+(d+j*e)*(D+j*E),times u U,
    plus (times u V) (times U v),plus (plus (times u W) (times U w))
      (times (plus v (times t w)) (plus V (times t W))),by ring⟩

theorem enclose (h : Holds j a x) : Enc Q a.range x := by
  obtain ⟨t,c,d,e,u,v,w,rfl⟩ := h
  exact plus u (times t (plus v (times t w)))

theorem sig (h : Holds j a x) : Holds j a.activate (sigmoid x) := by
  obtain ⟨t,c,d,e,u,v,w,rfl⟩ := h
  have s := plus v (times t w)
  obtain ⟨r,hr,eq⟩ := taylor c (j*(d+j*e))
  have hrj : Enc Q (span n) (r*j) := by
    have ht : Enc Q (span n) 0 := by simp [span,Enc]; positivity
    unfold Enc at t ht ⊢
    rw [zero_mul] at ht
    rw [mul_assoc]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left t.1 hr.1.le,
        mul_le_mul_of_nonpos_right hr.2.le ht.1]
    · nlinarith [mul_le_mul_of_nonneg_left t.2 hr.1.le,
        mul_le_mul_of_nonneg_right hr.2.le ht.2]
  have he := act_sound (plus u (times hrj s))
  have hd := times (act_sound u) (minus (XorGrid.one Q) (act_sound u))
  have one := minus (XorGrid.one Q) he
  refine ⟨t,sigmoid c,slope (sigmoid c)*d,
    slope (sigmoid c)*e + 1/2*curvature (sigmoid (c+r*j*(d+j*e)))*((d+j*e)*(d+j*e)),
    act_sound u,times hd v,plus (times hd w)
      (times (halve (times (times he one) (minus one he))) (times s s)),?_⟩
  rw [eq,← mul_assoc r (j:ℝ)]
  ring

end Holds
end Form
end GeneralizedIntervalArithmetic.XorQuadratic
