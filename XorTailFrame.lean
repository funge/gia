import XorTailChange

namespace GeneralizedIntervalArithmetic.XorTail
open XorOrbit Real
noncomputable section

-- Work at an arbitrary real time n > 0 and specialize to the discrete
-- training orbit only at the end. The step itself is always discrete.
structure Frame where
  n : ℝ
  s : State

namespace Frame
variable (p : Frame)
def next : Frame := ⟨p.n+1,p.s.next⟩
def x := 1/p.s.v
def a := p.x^2
def h := 1/p.n
def r := p.s.v^2 / √p.n
def P := p.s.v^2 * err p.s.b
def Q := p.s.v^2 * p.s.f
def G := p.s.v^2 * p.s.g
def L := 36-2*p.P-9*p.Q
def K := p.P-45*p.Q/8
def A := p.s.v^2 * (row p.n p.s.x-2)
def B := p.s.v^2 * (row p.n p.s.y-9/2)
def C := p.s.v^2 * (row p.n p.s.z-11/2)
def H := p.A+2*p.B+p.C
def S := row p.n p.s.x+2*row p.n p.s.y+row p.n p.s.z

def E (z : ℝ) := p.r * √(2*row p.n z)
def b0 := p.A-p.E p.s.x*row p.n p.s.x
def b1 := p.B-p.E p.s.y*row p.n p.s.y
def b2 := p.C-p.E p.s.z*row p.n p.s.z
def c0 := 2+p.a*p.b0
def c1 := 9/2+p.a*p.b1
def c2 := 11/2+p.a*p.b2
def ell := p.P*p.c0+2*p.Q*p.c1-p.G*p.c2
def V := 2+p.a*(p.b0-p.ell)
def j := p.P*(1-p.a*p.P)*p.c0
def k := p.Q*(1-p.a*p.Q)*p.c1
def m := p.G*(1-p.a*p.G)*p.c2
def db := p.j-2*p.k+p.m
def dq := 3*p.k-p.j-2*p.m
def F := 1+p.h*p.x*p.V
def R := 2*p.V+p.h*p.x*p.V^2

theorem scaled (n : ℕ) : (Frame.mk n (orbit n)).S = XorScaledDescent.scaled n := by
  rw [XorScaledDescent.scaled,← exact_run,State.batch]
  simp only [S,row]
  ring

variable {p}
theorem nh (hn : 0 < p.n) : p.n*p.h=1 := by unfold h; field_simp
theorem vx (hv : 0 < p.s.v) : p.s.v*p.x=1 := by unfold x; field_simp
theorem va (hv : 0 < p.s.v) : p.s.v^2*p.a=1 := by rw [a,← mul_pow,vx hv,one_pow]
theorem h_eq (hn : 0 < p.n) (hv : 0 < p.s.v) : p.h=p.r^2*p.a^2 := by
  rw [r,div_pow,Real.sq_sqrt hn.le,a,x,h]
  field_simp

theorem err_eq (hn : 0 < p.n) (hv : 0 < p.s.v) (z : ℝ) : err z = p.a*p.E z := by
  have hz : 0 < err z := by rw [err_formula]; positivity
  rw [E,row,show 2*(p.n*err z^2/2)=p.n*err z^2 by ring,Real.sqrt_mul hn.le,
    Real.sqrt_sq hz.le,r,a,x]
  field_simp

theorem row_eq (hv : 0 < p.s.v) (z c : ℝ) :
    row p.n z = c+p.a*(p.s.v^2*(row p.n z-c)) := by
  rw [← mul_assoc,mul_comm p.a,va hv]; ring

theorem score (hv : 0 < p.s.v) : p.S=33/2+p.a*p.H := by
  unfold S H A B C
  linear_combination -(row p.n p.s.x+2*row p.n p.s.y+row p.n p.s.z-33/2) * va hv

theorem ap (hv : 0 < p.s.v) : p.s.a = 1-p.a*p.P := by
  rw [P,← mul_assoc,mul_comm p.a,va hv,one_mul,State.a,XorOrbit.flip]
theorem aq (hv : 0 < p.s.v) : p.s.f = p.a*p.Q := by
  rw [Q,← mul_assoc,mul_comm p.a,va hv,one_mul]
theorem ag (hv : 0 < p.s.v) : p.s.g = p.a*p.G := by
  rw [G,← mul_assoc,mul_comm p.a,va hv,one_mul]

theorem third (hv : 0 < p.s.v) :
    p.G = p.a^2*p.P*p.Q^2 /
      ((1-p.a*p.P)*(1-p.a*p.Q)^2+p.a^3*p.P*p.Q^2) := by
  have hA := LogisticModelInference.sigmoid_range p.s.b
  have hB := LogisticModelInference.sigmoid_range (p.s.b-p.s.w)
  change 0 < p.s.a ∧ p.s.a < 1 at hA
  change 0 < p.s.f ∧ p.s.f < 1 at hB
  have den : 0 < p.s.a*(1-p.s.f)^2+(1-p.s.a)*p.s.f^2 := by
    have := hA.1
    have := hB.1
    have := sub_pos.mpr hA.2
    have := sub_pos.mpr hB.2
    positivity
  have den' : 0 < (1-p.a*p.P)*(1-p.a*p.Q)^2+p.a^3*p.P*p.Q^2 := by
    rw [ap hv,aq hv] at den
    convert den using 1
    ring
  have eq : p.s.g*(p.s.a*(1-p.s.f)^2+(1-p.s.a)*p.s.f^2) = (1-p.s.a)*p.s.f^2 := by
    obtain ⟨u,v⟩ := p.s.odds
    linear_combination -p.s.g*(1-p.s.f)*u + p.s.f*(1-p.s.a)*v
  rw [ap hv,aq hv,ag hv] at eq
  apply (eq_div_iff den'.ne').mpr
  apply mul_left_cancel₀ (show p.a ≠ 0 by unfold a x; positivity)
  linear_combination eq

private theorem mass_eq (hn : 0 < p.n) (hv : 0 < p.s.v) (z c : ℝ) :
    mass z = p.h*(c+p.a*(p.s.v^2*(row p.n z-c)-p.E z*row p.n z)) := by
  rw [mul_sub,← add_sub_assoc,← row_eq hv,← mul_assoc,← err_eq hn hv]
  unfold mass row
  linear_combination -(err z^2*(1-err z)/2) * nh hn

theorem increments (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.s.dv=p.h*p.V ∧ p.s.dc=p.h*(-p.c0+2*p.c1-p.c2) ∧
    p.s.dd=p.h*(p.c2-p.c1) ∧ p.s.db=p.h*(p.x*p.db) ∧
    p.s.dw=p.h*(p.x*(p.db+p.dq)) := by
  have ha : p.s.A=p.h*p.c0 := mass_eq hn hv p.s.x 2
  have hb : p.s.B=p.h*p.c1 := mass_eq hn hv p.s.y (9/2)
  have hc : p.s.C=p.h*p.c2 := mass_eq hn hv p.s.z (11/2)
  have vr : p.s.v*p.a=p.x := by rw [a,sq,← mul_assoc,vx hv,one_mul]
  have hj : p.s.H*p.s.A=p.h*p.x*p.j := by
    rw [State.H,ap hv,ha,j,sub_sub_cancel]
    linear_combination (1-p.a*p.P)*p.P*p.h*p.c0*vr
  have hk : p.s.I*p.s.B=p.h*p.x*p.k := by
    rw [State.I,aq hv,hb,k]
    linear_combination (1-p.a*p.Q)*p.Q*p.h*p.c1*vr
  have hm : p.s.J*p.s.C=p.h*p.x*p.m := by
    rw [State.J,ag hv,hc,m]
    linear_combination (1-p.a*p.G)*p.G*p.h*p.c2*vr
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [State.dv,ha,hb,hc,ap hv,aq hv,ag hv,V,ell,c0]; ring
  · rw [State.dc,ha,hb,hc]
    ring
  · rw [State.dd,hb,hc]
    ring
  · rw [State.db,hj,mul_assoc 2,hk,hm,db]; ring
  · rw [State.dw,hk,hm,db,dq]; ring

end Frame
end
end GeneralizedIntervalArithmetic.XorTail
