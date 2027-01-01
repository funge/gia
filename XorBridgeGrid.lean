import XorTailSeries

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail.Series

-- Affine enclosure in six independent displacements and a displacement
-- along the axis v. The seventh coefficient uses a separate field.
abbrev Axis := Fin 6
abbrev Vec (α : Type) := Axis → α
def neg (a : I) : I := (-a.2,-a.1)
def mag (a : I) := max (-a.1) a.2
def sym (m : ℤ) : I := (-m,m)
def hull (a b : I) : I := (min a.1 b.1,max a.2 b.2)
def invI (a : I) : I :=
  (rnd false ((scale prec : ℤ)^2) a.2.toNat,rnd true ((scale prec : ℤ)^2) a.1.toNat)

def newton (n : ℕ) : ℕ → ℕ
  | 0 => 4*scale prec
  | k+1 => let t := newton n k; (t+n/t)/2
-- At n = k² - 1 integer Newton can alternate between k and k - 1.
-- Correct an overshoot before checking both inequalities in rootOk.
def root (i : ℤ) : ℤ :=
  let n := i.toNat*scale prec
  let k := newton n 9
  if n < k*k then (k:ℤ)-1 else k
def sqrtI (a : I) : I := (root a.1,root a.2+1)
def rootOk (a : I) : Bool :=
  decide (0 < (sqrtI a).1 ∧ (sqrtI a).1^2 ≤ a.1*scale prec ∧
    0 < a.2 ∧ a.2*scale prec ≤ (sqrtI a).2^2 ∧ 0 < (sqrtI a).2)

structure Form where
  ok : Bool
  f : I
  c : I
  t : I
  g : Vec I

-- These forms are reduced by the kernel. Keep them proof-only to avoid
-- native compiler closure declarations in the audited namespace.
noncomputable def pureI (a : I) : Form := ⟨true,a,a,zero,fun _ => zero⟩
noncomputable def lit (n : ℤ) (d : ℕ := 1) : Form := pureI (range n n d)
noncomputable def plusF (a b : Form) : Form :=
  ⟨a.ok && b.ok,add a.f b.f,add a.c b.c,add a.t b.t,fun i => add (a.g i) (b.g i)⟩
noncomputable def negF (a : Form) : Form := ⟨a.ok,neg a.f,neg a.c,neg a.t,fun i => neg (a.g i)⟩
noncomputable def timesF (a b : Form) : Form :=
  ⟨a.ok && b.ok,prod a.f b.f,prod a.c b.c,add (prod a.c b.t) (prod b.f a.t),
    fun i => add (prod a.c (b.g i)) (prod b.f (a.g i))⟩
noncomputable def invF (a : Form) : Form :=
  let f := invI a.f
  let c := invI a.c
  let m := neg (prod f c)
  ⟨a.ok && decide (0 < a.f.1 ∧ 0 < a.c.1),f,c,prod m a.t,fun i => prod m (a.g i)⟩
noncomputable def sqrtF (a : Form) : Form :=
  let f := sqrtI a.f
  let c := sqrtI a.c
  let m := invI (add f c)
  ⟨a.ok && (rootOk a.f && rootOk a.c),f,c,prod m a.t,fun i => prod m (a.g i)⟩
noncomputable def thetaF (a : Form) : Form :=
  {pureI (range 49 51 100) with ok := a.ok && decide (100*mag a.f ≤ scale prec)}

noncomputable instance : Add Form := ⟨plusF⟩
noncomputable instance : Neg Form := ⟨negF⟩
noncomputable instance : Sub Form := ⟨fun a b => a + -b⟩
noncomputable instance : Mul Form := ⟨timesF⟩
noncomputable instance : Div Form := ⟨fun a b => a*invF b⟩

noncomputable def remF (u d h : Form) : Form :=
  let t := thetaF (h*d)
  let f := lit 1+h*d*t
  (lit 1-u)*d*(t-(lit 1-u)*f)/(lit 1+h*d*(lit 1-u)*f)
noncomputable def changeF (u d h : Form) : Form := (lit 1-u)+h*remF u d h
noncomputable def corrF (a r h m E t : Form) :=
  let d := lit 1 2+a*t
  let k := changeF (a*E) d h
  m*(r*r)*a*(-lit 2*d*remF (a*E) d h-lit 2*d*k+(lit 1+h)*(d*k*(d*k)))

structure Result where
  V : Form
  step : Form
  drop : Form
  slope : Vec Form

noncomputable def field (v : Form) (Y : Vec Form) : Result :=
  let u := Y 0
  let w := Y 1
  let H := Y 2
  let L := Y 3
  let K := Y 4
  let r := Y 5
  let x := invF v
  let a := x*x
  let h := r*r*(a*a)
  let Q := (lit 36-L-lit 2*K)*lit 4 81
  let P := K+lit 45 8*Q
  let G := a*a*P*(Q*Q)/((lit 1-a*P)*((lit 1-a*Q)*(lit 1-a*Q))+a*a*a*P*(Q*Q))
  let A := (u+lit 1 5*H-lit 7 25*(w+lit 59 200*H))*lit 625 597
  let B := w+lit 59 200*H-lit 4 25*A
  let C := H-A-lit 2*B
  let m0 := lit 2+a*A
  let m1 := lit 9 2+a*B
  let m2 := lit 11 2+a*C
  let e := r*sqrtF (lit 2*m0)
  let f := r*sqrtF (lit 2*m1)
  let g := r*sqrtF (lit 2*m2)
  let b0 := A-e*m0
  let b1 := B-f*m1
  let b2 := C-g*m2
  let c0 := lit 2+a*b0
  let c1 := lit 9 2+a*b1
  let c2 := lit 11 2+a*b2
  let l := P*c0+lit 2*Q*c1-G*c2
  let V := lit 2+a*(b0-l)
  let j := P*(lit 1-a*P)*c0
  let k := Q*(lit 1-a*Q)*c1
  let m := G*(lit 1-a*G)*c2
  let p := j-lit 2*k+m
  let q := lit 3*k-j-lit 2*m
  let F := lit 1+h*x*V
  let R := lit 2*V+h*x*(V*V)
  let z0 := p*changeF (a*P) (x*p) h
  let z1 := q*changeF (a*Q) (x*q) h
  let z2 := (p+lit 2*q)*changeF (a*G) (x*(p+lit 2*q)) h
  let t0 := lit 2*b0-lit 2*b1+b2-l-P*(V-F*z0)
  let t1 := -b0+lit 3*b1-lit 2*b2-Q*(V-F*z1)
  let t2 := b0-lit 4*b1+lit 3*b2+G*(V-F*z2)
  let da := corrF a r h m0 e t0
  let db := corrF a r h m1 f t1
  let dc := corrF a r h m2 g t2
  let forcing := lit 2*(e*m0+lit 2*f*m1+g*m2)+lit 4*(l+P*(V-F*z0))+
    lit 18*Q*(V-F*z1)-lit 11*G*(V-F*z2)-lit 2*a*(b0*t0+lit 2*b1*t1+b2*t2)
  let drop := H-forcing-(da+lit 2*db+dc)
  let A' := da+m0*(e-lit 2*(lit 1-a*e)*t0)
  let B' := db+m1*(f-lit 2*(lit 1-a*f)*t1)
  let dP := P*(R-F*F*z0)
  let dQ := Q*(R-F*F*z1)
  let dr := (x*R-invF (lit 1+sqrtF (lit 1+h)))/sqrtF (lit 1+h)
  let du := F*F*(A'+lit 7 25*B'-lit 1 5*(-drop))+x*R*u
  let dw := F*F*(B'+lit 4 25*A'-lit 59 200*(-drop))+x*R*w
  let dH := x*R*H-F*F*drop
  let dL := -lit 2*dP-lit 9*dQ
  let dK := dP-lit 45 8*dQ
  ⟨V,h*V,drop,![du/V,dw/V,dH/V,x*dL/V,x*dK/V,r*dr/V]⟩

structure Slab where
  lo : ℤ
  hi : ℤ
  over : ℤ
  a : Vec ℤ
  b : Vec ℤ
  r : Vec ℤ
  B : Vec ℤ

def six (f : Axis → I) :=
  add (add (add (f 0) (f 1)) (add (f 2) (f 3))) (add (f 4) (f 5))

def every (f : Axis → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

namespace Slab
def len (s : Slab) := s.hi-s.lo
def line (a b : ℤ) (t : I) := add (pt a) (prod (pt b) t)
def mid (s : Slab) := half (pt s.len)
def center (s : Slab) (i : Axis) (t : I) := line (s.a i) (s.b i) t
def rad (s : Slab) (i : Axis) (t : I) := line (s.r i) (s.B i) t
def width (s : Slab) (i : Axis) := (s.rad i (0,s.len)).2
noncomputable def v (s : Slab) : Form :=
  ⟨true,(s.lo,s.hi),add (pt s.lo) s.mid,pt (scale prec),fun _ => zero⟩
noncomputable def Y (s : Slab) (i : Axis) : Form :=
  ⟨true,add (s.center i (0,s.len)) (sym (s.width i)),s.center i s.mid,pt (s.b i),
    fun j => if i=j then pt (scale prec) else zero⟩
noncomputable def res (s : Slab) := field s.v s.Y
def deviation (s : Slab) (j : Form) := add j.c (prod (sym s.mid.2) j.t)
def certificate (s : Slab) (j : Form) :=
  add (s.deviation j) (six fun i => prod (j.g i) (sym (s.width i)))

def need (s : Slab) (i : Axis) (j : Form) (t : I) :=
  add (sym (mag (sub (s.deviation j) (pt (s.b i)))))
    (six fun k => prod (j.g k) (if i=k then s.rad k t else sym (s.rad k t).2))
def face (s : Slab) (i : Axis) (j : Form) :=
  j.ok && decide (0 ≤ (s.rad i (0,s.len+s.over)).1 ∧
    0 ≤ (add (pt (scale prec)) (prod (0,s.over) (j.g i))).1 ∧
    (s.need i j zero).2 ≤ s.B i ∧
    (s.need i j (pt s.len)).2 ≤ s.B i)
noncomputable def valid (s : Slab) :=
  let e := s.res
  e.V.ok && e.step.ok && e.drop.ok &&
  decide (0 < s.lo ∧ 0 < s.len ∧ 0 ≤ s.over ∧ 0 < e.V.f.1 ∧
    e.step.f.2 ≤ s.over ∧ 0 < (s.certificate e.drop).1) &&
  every (fun i => s.face i (e.slope i))
end Slab

end GeneralizedIntervalArithmetic.XorBridge
