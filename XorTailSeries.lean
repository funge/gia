import XorTailInvariant

namespace GeneralizedIntervalArithmetic.XorTail.Series
open XorGrid

-- Intervals have 64 fractional bits. For the normalized tail x lies in
-- [0,1/250], included in [0,1/200]. Round both endpoints outwards.
abbrev prec := 64
def range (l u : ℤ) (d : ℕ := 1) : I :=
  (rnd false (l*scale prec) d,rnd true (u*scale prec) d)
def zero := range 0 0
def X := range 0 1 250
def prod := mul prec
abbrev In := Enc prec

theorem enclose {z : ℝ} {l u : ℤ} {d : ℕ} (h : (l:ℝ)/d ≤ z ∧ z ≤ (u:ℝ)/d) :
    In (range l u d) z := by
  have a := rounding prec false (l*scale prec) d
  have b := rounding prec true (u*scale prec) d
  have eq (v : ℤ) : ((v*scale prec:ℤ):ℝ)/d/scale prec=(v:ℝ)/d := by
    push_cast
    rw [mul_div_right_comm,mul_div_cancel_right₀ _ (pos prec).ne']
  rw [eq] at a b
  exact ⟨(div_le_iff₀ (pos _)).mp ((show val _ _ ≤ _ from a).trans h.1),
    (le_div_iff₀ (pos _)).mp (h.2.trans (show _ ≤ val _ _ from b))⟩

theorem inside {z : ℝ} {a : I} (h : In a z) (l u : ℤ) (d : ℕ)
    (hd : 0 < d)
    (c : l*scale prec ≤ a.1*d ∧ a.2*d ≤ u*scale prec) :
    (l:ℝ)/d ≤ z ∧ z ≤ (u:ℝ)/d := by
  have dp : (0:ℝ) < d := by positivity
  have a1 : (l:ℝ)*scale prec ≤ a.1*(d:ℝ) := by exact_mod_cast c.1
  have a2 : (a.2:ℝ)*d ≤ u*(scale prec:ℝ) := by exact_mod_cast c.2
  obtain ⟨lo,hi⟩ := ends h
  exact ⟨((div_le_div_iff₀ dp (pos _)).mpr a1).trans lo,
    hi.trans ((div_le_div_iff₀ (pos _) dp).mpr a2)⟩

structure Box where
  a : I
  b : I
  c : I
  d : I
  e : I

def tail (p : Box) := add p.d (prod X p.e)
def second (p : Box) := add p.c (prod X (tail p))
def first (p : Box) := add p.b (prod X (second p))
def value (p : Box) := add p.a (prod X (first p))

def sum (p q : Box) : Box :=
  ⟨add p.a q.a,add p.b q.b,add p.c q.c,add p.d q.d,add p.e q.e⟩

def convolution (p q : Box) : Box :=
  ⟨prod p.a q.a,
   add (prod p.a q.b) (prod p.b q.a),
   add (add (prod p.a q.c) (prod p.b q.b)) (prod p.c q.a),
   add (add (add (prod p.a q.d) (prod p.b q.c)) (prod p.c q.b)) (prod p.d q.a),
   add (add (add (add (prod p.a q.e) (prod p.b (tail q))) (prod p.c (second q)))
     (prod p.d (first q))) (prod p.e (value q))⟩

-- A pointwise enclosure of a real polynomial plus its residual. No
-- differentiability or analytic expansion at the origin is assumed.
structure Fits (x z a b c d : ℝ) (q : Box) : Prop where
  hx : In X x
  ha : In q.a a
  hb : In q.b b
  hc : In q.c c
  hd : In q.d d
  rest : ∃ e, In q.e e ∧ z=a+x*(b+x*(c+x*(d+x*e)))

theorem iz : In zero 0 := by apply enclose; norm_num
variable {x z a b c d Z A B C D : ℝ} {p q : Box}

theorem Fits.total (l : Fits x z a b c d p) : In (value p) z := by
  obtain ⟨e,h,rfl⟩ := l.rest
  exact plus l.ha (times l.hx (plus l.hb (times l.hx
    (plus l.hc (times l.hx (plus l.hd (times l.hx h)))))))

theorem Fits.add (l : Fits x z a b c d p) (r : Fits x Z A B C D q) :
    Fits x (z+Z) (a+A) (b+B) (c+C) (d+D) (sum p q) := by
  obtain ⟨e,h,rfl⟩ := l.rest
  obtain ⟨f,k,rfl⟩ := r.rest
  exact ⟨l.hx,plus l.ha r.ha,plus l.hb r.hb,plus l.hc r.hc,plus l.hd r.hd,
    e+f,plus h k,by ring⟩

theorem Fits.mul (l : Fits x z a b c d p) (r : Fits x Z A B C D q) :
    Fits x (z*Z) (a*A) (a*B+b*A) (a*C+b*B+c*A) (a*D+b*C+c*B+d*A) (convolution p q) := by
  obtain ⟨e,h,rfl⟩ := l.rest
  obtain ⟨f,k,rfl⟩ := r.rest
  have v := plus r.hd (times r.hx k)
  have w := plus r.hc (times r.hx v)
  have y := plus r.hb (times r.hx w)
  refine ⟨l.hx,times l.ha r.ha,plus (times l.ha r.hb) (times l.hb r.ha),
    plus (plus (times l.ha r.hc) (times l.hb r.hb)) (times l.hc r.ha),
    plus (plus (plus (times l.ha r.hd) (times l.hb r.hc)) (times l.hc r.hb)) (times l.hd r.ha),
    _,plus (plus (plus (plus (times l.ha k) (times l.hb v)) (times l.hc w))
      (times l.hd y)) (times h r.total),?_⟩
  ring

theorem Fits.rewrite (l : Fits x z a b c d p) (e : z=Z)
    (i : a=A) (j : b=B) (k : c=C) (m : d=D) : Fits x Z A B C D p := by
  subst_vars
  exact l

theorem constant (hx : In X x) {i : I} (h : In i z) :
    Fits x z z 0 0 0 ⟨i,zero,zero,zero,zero⟩ :=
  ⟨hx,h,iz,iz,iz,0,iz,by ring⟩

theorem remainder (hx : In X x) (hp : 0 < x) (n : ℕ) (h : |z| ≤ n*x^4) :
    Fits x z 0 0 0 0 ⟨zero,zero,zero,zero,range (-(n:ℤ)) n⟩ := by
  refine ⟨hx,iz,iz,iz,iz,z/x^4,enclose ?_,by field_simp; ring⟩
  push_cast
  simp only [div_one,le_div_iff₀ (by positivity : 0 < x^4),div_le_iff₀ (by positivity : 0 < x^4)]
  simpa only [neg_mul] using abs_le.mp h

theorem rat (hx : In X x) (n : ℤ) (d : ℕ := 1) :
    Fits x ((n:ℝ)/d) ((n:ℝ)/d) 0 0 0 ⟨range n n d,zero,zero,zero,zero⟩ :=
  constant hx (enclose ⟨le_rfl,le_rfl⟩)

theorem lin (hx : In X x) {i : I} (h : In i z) :
    Fits x (x*z) 0 z 0 0 ⟨zero,i,zero,zero,zero⟩ :=
  ⟨hx,iz,h,iz,iz,0,iz,by ring⟩

theorem idX (hx : In X x) : Fits x x 0 1 0 0 ⟨zero,range 1 1,zero,zero,zero⟩ :=
  ⟨hx,iz,enclose (by norm_num),iz,iz,0,iz,by ring⟩

abbrev small (i : I) (l u : ℤ) := l*scale prec ≤ i.1 ∧ i.2 ≤ u*scale prec

theorem within {i : I} (h : In i z) (l u : ℤ) (c : small i l u) : (l:ℝ) ≤ z ∧ z ≤ (u:ℝ) := by
  have t := inside h l u 1 (by decide) (by simpa [small] using c)
  simpa using t

theorem Fits.bound (h : Fits x z a b c d p) (l u : ℤ) (b : small (value p) l u) :
    (l:ℝ) ≤ z ∧ z ≤ (u:ℝ) := within h.total l u b

theorem Fits.quad (h : Fits x z a b c d p) (n : ℕ) (k : small (second p) (-(n:ℤ)) n) :
    ∃ u : ℝ, |u| ≤ n ∧ z=a+x*(b+x*u) := by
  obtain ⟨e,r,rfl⟩ := h.rest
  have m := within (plus h.hc (times h.hx (plus h.hd (times h.hx r)))) _ _ k
  exact ⟨_,abs_le.mpr (by push_cast at m; exact m),rfl⟩

theorem Fits.cube (h : Fits x z a b c d p) (n : ℕ) (k : small (tail p) (-(n:ℤ)) n) :
    ∃ u : ℝ, |u| ≤ n ∧ z=a+x*(b+x*(c+x*u)) := by
  obtain ⟨e,r,rfl⟩ := h.rest
  have m := within (plus h.hd (times h.hx r)) _ _ k
  exact ⟨_,abs_le.mpr (by push_cast at m; exact m),rfl⟩

theorem Fits.fourth (h : Fits x z a b c d p) (n : ℕ) (k : small p.e (-(n:ℤ)) n) :
    ∃ u : ℝ, |u| ≤ n ∧ z=a+x*(b+x*(c+x*(d+x*u))) := by
  obtain ⟨e,r,rfl⟩ := h.rest
  have m := within r _ _ k
  exact ⟨_,abs_le.mpr (by push_cast at m; exact m),rfl⟩

end GeneralizedIntervalArithmetic.XorTail.Series
