import XorTailDynamics

namespace GeneralizedIntervalArithmetic.XorTail.Frame
noncomputable section

-- Use exact rationals for the change of basis. These free constants
-- occur in both directions of the map and nowhere in the optimizer.
def mix (A B H : ℝ) := A+7/25*B-1/5*H
def mix' (A B H : ℝ) := B+4/25*A-59/200*H
def u0 : ℝ := mix (80/9) (-16/9) 0
def w0 : ℝ := mix' (80/9) (-16/9) 0

variable (p : Frame)
def u := mix p.A p.B p.H
def w := mix' p.A p.B p.H
def U := p.s.v*(p.u-u0)
def W := p.s.v*(p.w-w0)
def y := p.s.v*p.L
def t := p.s.v*p.H
def kappa := p.s.v^2*p.K
def lam := p.s.v^2*p.L
def rho := p.s.v^4*p.r

def du := p.F^2*mix p.dA p.dB (-p.drop)+p.x*p.R*p.u
def dw := p.F^2*mix' p.dA p.dB (-p.drop)+p.x*p.R*p.w
def dP := p.P*(p.R-p.F^2*p.z0)
def dQ := p.Q*(p.R-p.F^2*p.z1)
def dL := -2*p.dP-9*p.dQ
def dK := p.dP-45*p.dQ/8

theorem recover :
    p.A=(p.u+1/5*p.H-7/25*(p.w+59/200*p.H))/(1-7/25*(4/25)) ∧
    p.B=p.w+59/200*p.H-4/25*p.A ∧ p.C=p.H-p.A-2*p.B ∧
    p.Q=(36-p.L-2*p.K)*4/81 ∧ p.P=p.K+45*p.Q/8 := by
  unfold u w mix mix' H L K
  constructor
  · ring
  exact ⟨by ring,by ring,by ring,by ring⟩

variable {p}
theorem changes (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.u=p.u+p.h*p.du ∧ p.next.w=p.w+p.h*p.dw ∧
    p.next.L=p.L+p.h*p.x*p.dL ∧ p.next.K=p.K+p.h*p.x*p.dK := by
  obtain ⟨a,b,_⟩ := rows hn hv
  have h := (loss hn hv).2
  obtain ⟨l,r⟩ := hidden hn hv
  unfold du dw u w mix mix' L K dL dK dP dQ
  rw [a,b,h,l,r]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem normalize (hv : 0 < p.s.v) :
    p.u=u0+p.x*p.U ∧ p.w=w0+p.x*p.W ∧ p.L=p.x*p.y ∧ p.H=p.x*p.t ∧
    p.K=p.x^2*p.kappa ∧ p.r=p.x^4*p.rho := by
  unfold U W y t kappa rho x
  field_simp

private theorem scaled_step {v V h F a e b z : ℝ} (f : v*F=v+h*V)
    (m : v*(a-z)=b) :
    v*F*(a+h*e-z) = b+h*(F*(v*e)+V*(a-z)) := by
  linear_combination m + (a-z)*f

theorem moves (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.U=p.U+p.h*(p.F*(p.s.v*p.du)+p.V*p.x*p.U) ∧
    p.next.W=p.W+p.h*(p.F*(p.s.v*p.dw)+p.V*p.x*p.W) ∧
    p.next.y=p.y+p.h*(p.F*p.dL+p.V*p.L) ∧
    p.next.lam=p.lam+p.h*p.x*(p.F^2*(p.s.v^2*p.dL)+p.R*p.lam) ∧
    p.next.kappa=p.kappa+p.h*p.x*(p.F^2*(p.s.v^2*p.dK)+p.R*p.kappa) ∧
    p.next.rho=p.rho*((1+p.h*p.drift)*p.F^4) := by
  obtain ⟨v,f⟩ := ratio hn hv
  have e : p.s.v*p.F=p.s.v+p.h*p.V := by rw [← v]; exact congrArg (p.s.v+·) (increments hn hv).1
  obtain ⟨a,b,l,k⟩ := changes hn hv
  obtain ⟨i,j,_⟩ := normalize hv
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [U,v,a,scaled_step e (show p.s.v*(p.u-u0)=p.U from rfl)]
    linear_combination p.h*p.V*i
  · rw [W,v,b,scaled_step e (show p.s.v*(p.w-w0)=p.W from rfl)]
    linear_combination p.h*p.V*j
  · unfold y
    rw [v,l]
    linear_combination p.L*e+p.F*p.h*p.dL*vx hv
  · unfold lam
    rw [v,l]
    linear_combination p.s.v^2*p.L*f
  · unfold kappa
    rw [v,k]
    linear_combination p.s.v^2*p.K*f
  · unfold rho
    rw [v,drift_eq hn hv]
    ring

end
end GeneralizedIntervalArithmetic.XorTail.Frame
