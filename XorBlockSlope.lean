import XorLongBatch
import XorDescentBounds

namespace GeneralizedIntervalArithmetic.XorBlocks
open XorGrid (I Five Enc scale pt add sub mul plus minus times)
open XorFast (Q act act_sound)
open LogisticModelInference (sigmoid)
open SigmoidBackprop (slope sigmoid_deriv Params gradient predict hidden)
open SigmoidXorBatch (X Y bits targets)
open SigmoidBatch (grad)

/-- An ordinary enclosure, a base value, and a secant coefficient for
the same step index throughout the batch. -/
structure Form where
  full : I
  base : I
  rate : I

namespace Form
instance : Add Form := ⟨fun a b =>
  ⟨add a.full b.full,add a.base b.base,add a.rate b.rate⟩⟩
instance : Sub Form := ⟨fun a b =>
  ⟨sub a.full b.full,sub a.base b.base,sub a.rate b.rate⟩⟩
instance : Mul Form := ⟨fun a b =>
  ⟨mul Q a.full b.full,mul Q a.base b.base,
   add (mul Q a.base b.rate) (mul Q b.full a.rate)⟩⟩

def literal (z : ℤ) : Form := ⟨pt z,pt z,pt 0⟩
def activate (a : Form) : Form :=
  let y := act Q a.full
  ⟨y,act Q a.base,mul Q (XorGrid.slope Q y) a.rate⟩

def range (a : Form) (last : ℕ) : I :=
  add a.base (mul Q (0,last * (scale Q : ℤ)) a.rate)

def Holds (j : ℕ) (a : Form) (x : ℝ) : Prop :=
  Enc Q a.full x ∧ ∃ c d : ℝ, Enc Q a.full c ∧ Enc Q a.base c ∧
    Enc Q a.rate d ∧ x = c + j*d

namespace Holds
variable {a b : Form} {x y : ℝ} {j : ℕ}

theorem constant {z : ℤ} (h : Enc Q (pt z) x) : Holds j (literal z) x :=
  ⟨h,x,0,h,h,by simp [literal,Enc,pt],by simp⟩

theorem sum (h : Holds j a x) (k : Holds j b y) : Holds j (a+b) (x+y) := by
  obtain ⟨f,c,d,u,v,w,e⟩ := h
  obtain ⟨g,C,D,U,V,W,E⟩ := k
  exact ⟨plus f g,c+C,d+D,plus u U,plus v V,plus w W,by rw [e,E]; ring⟩

theorem diff (h : Holds j a x) (k : Holds j b y) : Holds j (a-b) (x-y) := by
  obtain ⟨f,c,d,u,v,w,e⟩ := h
  obtain ⟨g,C,D,U,V,W,E⟩ := k
  exact ⟨minus f g,c-C,d-D,minus u U,minus v V,minus w W,by rw [e,E]; ring⟩

theorem prod (h : Holds j a x) (k : Holds j b y) : Holds j (a*b) (x*y) := by
  obtain ⟨f,c,d,u,v,w,e⟩ := h
  obtain ⟨g,C,D,U,V,W,E⟩ := k
  exact ⟨times f g,c*C,c*D+y*d,times u U,times v V,plus (times v W) (times g w),
    by rw [e,E]; ring⟩

private theorem between {q : I} (h : Enc Q q x) (k : Enc Q q y) (lt : x < y) :
    ∃ z, Enc Q q z ∧ sigmoid y - sigmoid x = slope (sigmoid z) * (y-x) := by
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope sigmoid (fun t => slope (sigmoid t)) lt
    (continuous_iff_continuousAt.mpr fun t => (sigmoid_deriv t).continuousAt).continuousOn
    (fun t _ => sigmoid_deriv t)
  exact ⟨z,⟨h.1.trans (mul_le_mul_of_nonneg_right hz.1.le (XorGrid.pos Q).le),
    (mul_le_mul_of_nonneg_right hz.2.le (XorGrid.pos Q).le).trans k.2⟩,
    ((eq_div_iff (sub_pos.mpr lt).ne').mp eq).symm⟩

theorem sig (h : Holds j a x) : Holds j a.activate (sigmoid x) := by
  obtain ⟨f,c,d,u,v,w,e⟩ := h
  have sec : ∃ z, Enc Q a.full z ∧ sigmoid x - sigmoid c = slope (sigmoid z) * (x-c) := by
    rcases lt_trichotomy c x with l|rfl|l
    · exact between u f l
    · exact ⟨_,u,by simp⟩
    · obtain ⟨z,hz,eq⟩ := between f u l
      exact ⟨z,hz,by linarith⟩
  obtain ⟨z,hz,eq⟩ := sec
  have s := act_sound hz
  refine ⟨act_sound f,sigmoid c,slope (sigmoid z)*d,act_sound u,act_sound v,
    times (times s (minus (XorGrid.one Q) s)) w,?_⟩
  linear_combination eq + slope (sigmoid z) * e

theorem enclose {last : ℕ} (h : Holds j a x) (hj : j ≤ last) : Enc Q (a.range last) x := by
  obtain ⟨_,c,d,_,v,w,rfl⟩ := h
  have t : Enc Q (0,last * (scale Q : ℤ)) j := by
    simp only [Enc,Int.cast_zero,Int.cast_mul,Int.cast_natCast]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (XorGrid.pos Q).le⟩
  exact plus v (times t w)

end Holds
end Form

open Form (Holds literal activate)

def Tracks (j : ℕ) (a : Five Form) (p : Params ℝ 2 1) :=
  (∀ i, Holds j a.d (p.1 i)) ∧ (∀ i, Holds j a.w (p.2.1 0 i)) ∧
  Holds j a.b (p.2.2.1 0) ∧ Holds j a.v (p.2.2.2.1 0) ∧ Holds j a.c p.2.2.2.2

structure Row where
  delta : Form
  hiddenDelta : Form
  readout : Form

def factor (y : Form) := y * (literal (scale Q) - y)
def row (v h o : Form) (t : ℤ) : Row :=
  let a := activate h
  let y := activate (o + v*a)
  let δ := (y - literal t) * factor y
  ⟨δ,δ*v*factor a,δ*a⟩

def slopes (m : Five Form) : Five Form :=
  let r := row m.v m.b m.c 0
  let s := row m.v (m.b+m.w) (m.c+m.d) (scale Q)
  let t := row m.v (m.b+m.w+m.w) (m.c+m.d+m.d) 0
  ⟨s.delta+t.delta,s.hiddenDelta+t.hiddenDelta,
   r.hiddenDelta+s.hiddenDelta+s.hiddenDelta+t.hiddenDelta,
   r.readout+s.readout+s.readout+t.readout,r.delta+s.delta+s.delta+t.delta⟩

private def lin (b w : Form) : Fin 4 → Form := ![b,b+w,b+w,b+w+w]
private def target : Fin 4 → ℤ := ![0,scale Q,scale Q,0]

variable {j : ℕ} {p : Params ℝ 2 1} {m : Five Form}

private theorem linear {b w : Form} {c : ℝ} {v : Fin 2 → ℝ}
    (hb : Holds j b c) (hw : ∀ i, Holds j w (v i)) (i : Fin 4) :
    Holds j (lin b w i) (IntervalDotProduct.dot v (X i) + c) := by
  fin_cases i <;> simp [IntervalDotProduct.dot,Fin.sum_univ_two,lin,X,bits]
  · exact hb
  · exact add_comm c (v 1) ▸ hb.sum (hw 1)
  · exact add_comm c (v 0) ▸ hb.sum (hw 0)
  · convert (hb.sum (hw 0)).sum (hw 1) using 1
    ring

private theorem factor_sound {a : Form} {x : ℝ} (h : Holds j a x) :
    Holds j (factor a) (slope x) := h.prod ((Form.Holds.constant (XorGrid.one Q)).diff h)

private theorem sample (h : Tracks j m p) (i : Fin 4) :
    let r := row m.v (lin m.b m.w i) (lin m.c m.d i) (target i)
    let g := gradient p (X i) (Y i)
    Holds j r.delta g.2.2.2.2 ∧ Holds j r.hiddenDelta (g.2.2.1 0) ∧
    Holds j r.readout (g.2.2.2.1 0) := by
  obtain ⟨hd,hw,hb,hv,hc⟩ := h
  have ha : Holds j (activate (lin m.b m.w i)) (hidden p (X i) 0) :=
    (linear hb hw i).sig
  have hy : Holds j (activate (lin m.c m.d i + m.v * activate (lin m.b m.w i)))
      (predict p (X i)) := by
    apply Form.Holds.sig
    convert (linear hc hd i).sum (hv.prod ha) using 1
    simp [SigmoidBackprop.logit,IntervalDotProduct.dot,Fin.sum_univ_one]
    ring
  have ht : Enc Q (pt (target i)) (Y i) := by
    fin_cases i <;> norm_num [target,Y,targets,bits,SigmoidXor.target,Enc,pt]
  have δ := (hy.diff (Form.Holds.constant ht)).prod (factor_sound hy)
  exact ⟨δ,(δ.prod hv).prod (factor_sound ha),δ.prod ha⟩

set_option maxHeartbeats 1600000 in
theorem slopes_sound (h : Tracks j m p) : Tracks j (slopes m) (grad .sum X Y p) := by
  have a := sample h 0
  have b := sample h 1
  have c := sample h 2
  have d := sample h 3
  simp only [grad,SigmoidBatch.factor,Rat.cast_one,one_smul,Fin.sum_univ_four,
    Tracks,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  refine ⟨?_,?_,((a.2.1.sum b.2.1).sum c.2.1).sum d.2.1,
    ((a.2.2.sum b.2.2).sum c.2.2).sum d.2.2,((a.1.sum b.1).sum c.1).sum d.1⟩
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact c.1.sum d.1
    · exact b.1.sum d.1
  · intro i
    fin_cases i <;> simp [gradient,X,bits]
    · exact c.2.1.sum d.2.1
    · exact b.2.1.sum d.2.1

end GeneralizedIntervalArithmetic.XorBlocks
