import XorBridgeArithmetic

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail.Series
noncomputable section

-- All coefficients are existential real witnesses at a single point.
-- The exact product and secant rules avoid differentiating the six
-- exponential remainder parameters or making any smoothness assumption.
structure Args where
  t : ℝ
  e : Vec ℝ

def Represents (y : Args) (a : Form) (x : ℝ) : Prop :=
  a.ok = true → In a.f x ∧ ∃ c t : ℝ, ∃ g : Vec ℝ,
    In a.c c ∧ In a.t t ∧ (∀ i, In (a.g i) (g i)) ∧
      x=c+t*y.t+∑ i, g i*y.e i

namespace Represents
variable {y : Args} {a b : Form} {x z : ℝ}

theorem pure {q : I} (h : In q x) : Represents y (pureI q) x := by
  exact fun _ => ⟨h,x,0,fun _ => 0,h,iz,fun _ => iz,by simp⟩

theorem number (y : Args) (n : ℤ) (d : ℕ := 1) : Represents y (lit n d) ((n:ℝ)/d) :=
  pure (enclose ⟨le_rfl,le_rfl⟩)

theorem plusR (u : Represents y a x) (v : Represents y b z) : Represents y (a+b) (x+z) := by
  intro h
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨a1,c,t,g,hc,ht,hg,e⟩ := u h
  obtain ⟨b1,d,s,f,hd,hs,hf,w⟩ := v k
  refine ⟨plus a1 b1,c+d,t+s,fun i => g i+f i,plus hc hd,plus ht hs,fun i => plus (hg i) (hf i),?_⟩
  simp only [add_mul,Finset.sum_add_distrib]; linarith

theorem negR (u : Represents y a x) : Represents y (-a) (-x) := by
  intro h
  obtain ⟨a1,c,t,g,hc,ht,hg,e⟩ := u h
  refine ⟨neg_mem a1,-c,-t,fun i => -g i,neg_mem hc,neg_mem ht,fun i => neg_mem (hg i),?_⟩
  simp only [neg_mul,Finset.sum_neg_distrib]; linarith

theorem subR (u : Represents y a x) (v : Represents y b z) : Represents y (a-b) (x-z) := by
  rw [sub_eq_add_neg x z]
  exact u.plusR v.negR

theorem mulR (u : Represents y a x) (v : Represents y b z) : Represents y (a*b) (x*z) := by
  intro h
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨a1,c,t,g,hc,ht,hg,e⟩ := u h
  obtain ⟨b1,d,s,f,hd,hs,hf,w⟩ := v k
  refine ⟨times a1 b1,c*d,c*s+z*t,fun i => c*f i+z*g i,times hc hd,
    plus (times hc hs) (times b1 ht),fun i => plus (times hc (hf i)) (times b1 (hg i)),?_⟩
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linear_combination z*e+c*w

private theorem unary {q : Form} {c t l m : ℝ} {g : Vec ℝ} {i : I}
    (f : In q.f z) (b : In q.c l) (d : In i m) (ht : In a.t t) (hg : ∀ k, In (a.g k) (g k))
    (et : q.t=prod i a.t) (eg : ∀ k, q.g k=prod i (a.g k))
    (e : x=c+t*y.t+∑ k, g k*y.e k) (eq : z=l+m*(x-c)) :
    In q.f z ∧ ∃ b t : ℝ, ∃ g : Vec ℝ, In q.c b ∧ In q.t t ∧ (∀ k, In (q.g k) (g k)) ∧
      z=b+t*y.t+∑ k, g k*y.e k := by
  refine ⟨f,l,m*t,fun k => m*g k,b,et.symm ▸ times d ht,
    fun k => (eg k).symm ▸ times d (hg k),?_⟩
  simp only [mul_assoc,← Finset.mul_sum]
  linear_combination eq+m*e

theorem invR (u : Represents y a x) : Represents y (invF a) x⁻¹ := by
  intro h
  simp only [invF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a1,c,t,g,hc,ht,hg,e⟩ := u h.1
  have l := inv_mem a1 h.2.1
  have r := inv_mem hc h.2.2
  refine unary (q := invF a) (a := a) l r (neg_mem (times l r)) ht hg rfl (fun _ => rfl) e ?_
  have xp := (real_pos h.2.1).trans_le (limits a1).1
  have cp := (real_pos h.2.2).trans_le (limits hc).1
  field_simp

theorem divR (u : Represents y a x) (v : Represents y b z) : Represents y (a/b) (x/z) := by
  rw [div_eq_mul_inv x z]; exact u.mulR v.invR

theorem sqrtR (u : Represents y a x) : Represents y (sqrtF a) (Real.sqrt x) := by
  intro h
  simp only [sqrtF,Bool.and_eq_true] at h
  obtain ⟨a1,c,t,g,hc,ht,hg,e⟩ := u h.1
  obtain ⟨l,p⟩ := root_mem a1 h.2.1
  obtain ⟨r,q⟩ := root_mem hc h.2.2
  have l' := (real_pos p).trans_le (limits l).1
  have r' := (real_pos q).trans_le (limits r).1
  refine unary (q := sqrtF a) (a := a) l r (inv_mem (plus l r) (add_pos p q)) ht hg rfl
    (fun _ => rfl) e ?_
  have a2 := Real.sq_sqrt (Real.sqrt_pos.mp l').le
  have b2 := Real.sq_sqrt (Real.sqrt_pos.mp r').le
  field_simp
  linear_combination a2-b2

theorem thetaR (u : Represents y a x) : Represents y (thetaF a) (XorTail.theta x) := by
  intro h
  simp only [thetaF,Bool.and_eq_true,decide_eq_true_eq] at h
  exact pure (y := y) (theta_mem (u h.1).1 h.2) rfl

end Represents
end
end GeneralizedIntervalArithmetic.XorBridge
