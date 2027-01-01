import XorTailLogits

namespace GeneralizedIntervalArithmetic.XorTail.Frame
open XorOrbit Real
noncomputable section
variable (p : Frame)

def phiAt (z t : ℝ) := phi p.a p.r p.h (row p.n z) (p.E z) t (theta (p.h*(1/2+p.a*t)))
def corr (z t : ℝ) := correction p.a p.r p.h (row p.n z) (p.E z) t (theta (p.h*(1/2+p.a*t)))
def dA := p.phiAt p.s.x p.t0
def dB := p.phiAt p.s.y p.t1
def dC := p.phiAt p.s.z p.t2
def drop := -(p.dA+2*p.dB+p.dC)

def forcing :=
  2*(p.E p.s.x*row p.n p.s.x+2*p.E p.s.y*row p.n p.s.y+p.E p.s.z*row p.n p.s.z)
  + 4*(p.ell+p.P*(p.V-p.F*p.z0)) + 18*p.Q*(p.V-p.F*p.z1) - 11*p.G*(p.V-p.F*p.z2)
  - 2*p.a*(p.b0*p.t0+2*p.b1*p.t1+p.b2*p.t2)

variable {p}

private theorem collect (a A B C E D t w : ℝ)
    (e : B=A-E*C) (f : C=D+a*A) :
    w+C*(E-2*(1-a*E)*t) = w+E*C-2*D*t-2*a*B*t := by
  rw [e,f]
  ring

-- Cancellation of the large linear terms before interval evaluation.
theorem drop_eq (hv : 0 < p.s.v) :
    p.drop=p.H-p.forcing-(p.corr p.s.x p.t0+2*p.corr p.s.y p.t1+p.corr p.s.z p.t2) := by
  have tx : -4*p.t0-18*p.t1-11*p.t2 =
      -(p.b0+2*p.b1+p.b2) + 4*(p.ell+p.P*(p.V-p.F*p.z0)) +
      18*p.Q*(p.V-p.F*p.z1)-11*p.G*(p.V-p.F*p.z2) := by
    rw [t0,t1,t2]; ring
  have sum : p.b0+2*p.b1+p.b2 = p.H -
      (p.E p.s.x*row p.n p.s.x+2*p.E p.s.y*row p.n p.s.y+p.E p.s.z*row p.n p.s.z) := by
    rw [b0,b1,b2,H]; ring
  rw [sum] at tx
  unfold drop dA dB dC phiAt phi forcing corr
  rw [collect _ p.A p.b0 _ _ 2 _ _ rfl (row_eq hv p.s.x 2),
    collect _ p.B p.b1 _ _ (9/2) _ _ rfl (row_eq hv p.s.y (9/2)),
    collect _ p.C p.b2 _ _ (11/2) _ _ rfl (row_eq hv p.s.z (11/2))]
  linear_combination -tx

private theorem change_row (hn : 0 < p.n) (hv : 0 < p.s.v)
    {z z' t : ℝ} (eq : z'=z+p.h*(1/2+p.a*t)) (c : ℝ) :
    p.next.s.v^2*(row p.next.n z'-c) =
      p.s.v^2*(row p.n z-c)+p.h*(p.F^2*p.phiAt z t+p.x*p.R*(p.s.v^2*(row p.n z-c))) := by
  obtain ⟨v,f⟩ := ratio hn hv
  have u : row p.next.n z'=row p.n z+p.h*p.a*p.phiAt z t :=
    row_step (nh hn) (h_eq hn hv) (err_eq hn hv _) eq
  rw [v,u]
  linear_combination p.s.v^2*(row p.n z-c)*f + p.F^2*p.h*p.phiAt z t*va hv

theorem rows (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.A=p.A+p.h*(p.F^2*p.dA+p.x*p.R*p.A) ∧
    p.next.B=p.B+p.h*(p.F^2*p.dB+p.x*p.R*p.B) ∧
    p.next.C=p.C+p.h*(p.F^2*p.dC+p.x*p.R*p.C) := by
  obtain ⟨x,y,z⟩ := logits hn hv
  exact ⟨change_row hn hv x 2,change_row hn hv y (9/2),change_row hn hv z (11/2)⟩

theorem loss (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.S=p.S-p.h*p.a*p.drop ∧ p.next.H=p.H+p.h*(p.x*p.R*p.H-p.F^2*p.drop) := by
  constructor
  · obtain ⟨x,y,z⟩ := logits hn hv
    unfold S drop dA dB dC phiAt
    rw [show p.next.n=p.n+1 from rfl,row_step (nh hn) (h_eq hn hv) (err_eq hn hv _) x,
      row_step (nh hn) (h_eq hn hv) (err_eq hn hv _) y,
      row_step (nh hn) (h_eq hn hv) (err_eq hn hv _) z]
    ring
  · obtain ⟨a,b,c⟩ := rows hn hv
    unfold H drop
    rw [a,b,c]
    ring

def drift (p : Frame) := (p.x*p.R-1/(1+√(1+p.h)))/√(1+p.h)

theorem drift_eq (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.r=p.r+p.h*(p.r*p.drift) := by
  have hp : 0 < 1+p.h := by unfold h; positivity
  have hs : √(p.n+1) = √p.n*√(1+p.h) := by
    rw [← Real.sqrt_mul hn.le,show p.n*(1+p.h)=p.n+1 by linarith [nh hn]]
  obtain ⟨v,f⟩ := ratio hn hv
  unfold r drift
  rw [v,show p.next.n=p.n+1 from rfl,hs,mul_pow,f]
  field_simp
  linear_combination -p.s.v^2*(√p.n)^2*√(1+p.h)*Real.sq_sqrt hp.le

end
end GeneralizedIntervalArithmetic.XorTail.Frame
