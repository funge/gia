import XorFormBatch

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

abbrev Tracks (j : ℕ) := XorFormBatch.Tracks (Holds j)
abbrev Row := XorFormBatch.Row Form
abbrev factor := XorFormBatch.factor literal
abbrev row := XorFormBatch.row literal activate
def slopes := XorFormBatch.slopes literal activate

theorem slopes_sound {j : ℕ} {p : Params ℝ 2 1} {m : Five Form} (h : Tracks j m p) :
    Tracks j (slopes m) (grad .sum X Y p) :=
  XorFormBatch.slopes_sound literal activate (Holds j)
    ⟨Holds.constant,Holds.sum,Holds.diff,Holds.prod,Holds.sig⟩ h

end GeneralizedIntervalArithmetic.XorBlocks
