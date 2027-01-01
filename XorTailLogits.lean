import XorTailFrame

namespace GeneralizedIntervalArithmetic.XorTail
open XorOrbit
noncomputable section

-- A hidden error e followed by a product with the changing readout.
def zeta (a x h U b : ℝ) := b*change (a*U) (x*b) h (theta (h*(x*b)))

private theorem product {v V x a h z z' U b : ℝ} (vx : v*x=1)
    (e : err z=a*U) (step : z'=z+h*(x*b)) :
    (v+h*V)*err z'=v*err z+h*a*U*(V-(1+h*x*V)*zeta a x h U b) := by
  rw [step,err_step,e,zeta]
  linear_combination -h*a*U*b*change (a*U) (x*b) h (theta (h*(x*b)))*vx

namespace Frame
variable (p : Frame)

def z0 := zeta p.a p.x p.h p.P p.db
def z1 := zeta p.a p.x p.h p.Q p.dq
def z2 := zeta p.a p.x p.h p.G (p.db+2*p.dq)
def t0 := 2*p.b0-2*p.b1+p.b2-p.ell-p.P*(p.V-p.F*p.z0)
def t1 := -p.b0+3*p.b1-2*p.b2-p.Q*(p.V-p.F*p.z1)
def t2 := p.b0-4*p.b1+3*p.b2+p.G*(p.V-p.F*p.z2)

theorem first_error : err p.s.b = 1-p.s.a := by
  rw [State.a,XorOrbit.flip,sub_sub_cancel]
theorem middle_error : err (p.s.w-p.s.b) = p.s.f := by
  rw [err,neg_sub,State.f]
theorem last_error : err (2*p.s.w-p.s.b) = p.s.g := by
  rw [err,neg_sub,State.g]

variable {p}

theorem products (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.s.v*(1-p.next.s.a) =
      p.s.v*(1-p.s.a)+p.h*p.a*p.P*(p.V-p.F*p.z0) ∧
    p.next.s.v*p.next.s.f =
      p.s.v*p.s.f+p.h*p.a*p.Q*(p.V-p.F*p.z1) ∧
    p.next.s.v*p.next.s.g =
      p.s.v*p.s.g+p.h*p.a*p.G*(p.V-p.F*p.z2) := by
  obtain ⟨dv,_,_,db,dw⟩ := increments hn hv
  have v : p.next.s.v=p.s.v+p.h*p.V := by simp only [next,State.next,dv]
  rw [v,← first_error,← first_error,← middle_error,← middle_error,← last_error,← last_error]
  refine ⟨product (vx hv) ?_ ?_,product (vx hv) ?_ ?_,product (vx hv) ?_ ?_⟩
  · rw [first_error,ap hv,sub_sub_cancel]
  · exact congrArg (p.s.b+·) db
  · rw [middle_error,aq hv]
  · simp only [next,State.next,db,dw]; ring
  · rw [last_error,ag hv]
  · simp only [next,State.next,db,dw]; ring

theorem logits (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.s.x=p.s.x+p.h*(1/2+p.a*p.t0) ∧
    p.next.s.y=p.s.y+p.h*(1/2+p.a*p.t1) ∧
    p.next.s.z=p.s.z+p.h*(1/2+p.a*p.t2) := by
  obtain ⟨dv,dc,dd,_⟩ := increments hn hv
  obtain ⟨e,f,g⟩ := products hn hv
  have v : p.next.s.v=p.s.v+p.h*p.V := congrArg (p.s.v+·) dv
  have c : p.next.s.c=p.s.c+p.h*(-p.c0+2*p.c1-p.c2) := congrArg (p.s.c+·) dc
  have d : p.next.s.d=p.s.d+p.h*(p.c2-p.c1) := congrArg (p.s.d+·) dd
  rw [c0,c1,c2] at c
  rw [c1,c2] at d
  refine ⟨?_,?_,?_⟩
  · unfold State.x t0
    have w : p.next.s.v=p.s.v+p.h*(2+p.a*(p.b0-p.ell)) := v
    linear_combination -e+w-c
  · unfold State.y t1
    linear_combination c-d-f
  · unfold State.z t2
    linear_combination 2*d-c+g

theorem ratio (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.s.v=p.s.v*p.F ∧ p.F^2=1+p.h*p.x*p.R := by
  constructor
  · change p.s.v+p.s.dv=_
    rw [(increments hn hv).1,F]
    linear_combination -p.h*p.V*vx hv
  · rw [F,R]; ring

theorem hidden (hn : 0 < p.n) (hv : 0 < p.s.v) :
    p.next.P=p.P+p.h*p.x*(p.P*(p.R-p.F^2*p.z0)) ∧
    p.next.Q=p.Q+p.h*p.x*(p.Q*(p.R-p.F^2*p.z1)) := by
  obtain ⟨dv,_,_,db,dw⟩ := increments hn hv
  obtain ⟨v,f⟩ := ratio hn hv
  have e : err p.s.b=p.a*p.P := by rw [first_error,ap hv,sub_sub_cancel]
  have b : p.next.s.b=p.s.b+p.h*(p.x*p.db) := congrArg (p.s.b+·) db
  have q : p.next.s.w-p.next.s.b=p.s.w-p.s.b+p.h*(p.x*p.dq) := by
    simp only [next,State.next,db,dw]
    ring
  constructor
  · have r : p.next.P=p.P*p.F^2*(1-p.h*p.x*p.z0) := by
      rw [show p.next.P=p.next.s.v^2*err p.next.s.b from rfl,v,b,err_step,e,z0,zeta]
      linear_combination p.P*p.F^2*(1-p.h*p.x*p.db*
        change (p.a*p.P) (p.x*p.db) p.h (theta (p.h*(p.x*p.db)))) * va hv
    rw [r]
    linear_combination p.P*f
  · have r : p.next.Q=p.Q*p.F^2*(1-p.h*p.x*p.z1) := by
      rw [show p.next.Q=p.next.s.v^2*p.next.s.f from rfl,v,← middle_error,q,err_step,
        middle_error,aq hv,z1,zeta]
      linear_combination p.Q*p.F^2*(1-p.h*p.x*p.dq*
        change (p.a*p.Q) (p.x*p.dq) p.h (theta (p.h*(p.x*p.dq)))) * va hv
    rw [r]
    linear_combination p.Q*f

end Frame
end
end GeneralizedIntervalArithmetic.XorTail
