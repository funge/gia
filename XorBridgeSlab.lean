import XorBridgeSlope
import XorTailCoordinates

namespace GeneralizedIntervalArithmetic.XorBridge
open XorGrid XorTail.Series
noncomputable section

theorem all_axes {f : Axis → Bool} (h : every f = true) : ∀ i, f i = true := by
  simp only [every,Bool.and_eq_true] at h
  intro i
  fin_cases i <;> tauto

theorem summation {f : Axis → I} {x : Axis → ℝ} (h : ∀ i, In (f i) (x i)) :
    In (six f) (∑ i, x i) := by
  have e := plus (plus (plus (h 0) (h 1)) (plus (h 2) (h 3))) (plus (h 4) (h 5))
  convert e using 1
  simp [Fin.sum_univ_succ]
  ring

theorem closed {i j : ℤ} {t : ℝ} (l : real i ≤ t) (u : t ≤ real j) : In (i,j) t :=
  en l u

theorem exactI (n : ℤ) : In (pt n) (real n) := point prec n

theorem half_mem {a : I} {z : ℝ} (h : In a z) : In (half a) (z/2) := by
  convert halve h using 1; ring

theorem lerp {l u t a b c d : ℝ} (w : l < u) (inT : t ∈ Set.Icc l u)
    (lo : a+l*b ≤ c+l*d) (hi : a+u*b ≤ c+u*d) :
    a+t*b ≤ c+t*d := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr w)
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr inT.2),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr inT.1)]

namespace Slab
variable (s : Slab)
def alpha (i : Axis) (t : ℝ) := real (s.a i)+t*real (s.b i)
def radius (i : Axis) (t : ℝ) := real (s.r i)+t*real (s.B i)

def region (t : ℝ) (Y : Vec ℝ) := ∀ i, |Y i - s.alpha i t| ≤ s.radius i t
def args (t : ℝ) (Y : Vec ℝ) : Args := ⟨t-real s.len/2,fun i => Y i - s.alpha i t⟩

variable {s} {t : ℝ} {Y : Vec ℝ}
theorem center_mem {b : I} (i : Axis) (h : In b t) :
    In (s.center i b) (s.alpha i t) := by
  unfold alpha
  rw [mul_comm]
  exact plus (exactI _) (times (exactI _) h)

theorem rad_mem {b : I} (i : Axis) (h : In b t) :
    In (s.rad i b) (s.radius i t) := by
  unfold radius
  rw [mul_comm]
  exact plus (exactI _) (times (exactI _) h)

theorem shift_mem (h : t ∈ Set.Icc (0:ℝ) (real s.len)) :
    In (sym s.mid.2) (t-real s.len/2) := by
  have u := (limits (half_mem (exactI s.len))).2
  apply sym_mem
  rw [abs_le]
  unfold mid
  constructor <;> linarith [h.1,h.2]

theorem width_mem (h : t ∈ Set.Icc (0:ℝ) (real s.len)) (r : s.region t Y) (i : Axis) :
    In (sym (s.width i)) ((s.args t Y).e i) := by
  have w : In (0,s.len) t := closed (by simpa using h.1) h.2
  exact sym_mem ((r i).trans (limits (rad_mem (s := s) i w)).2)

theorem v_mem (h : t ∈ Set.Icc (0:ℝ) (real s.len)) :
    Represents (s.args t Y) s.v (real s.lo+t) := by
  intro _
  have len : real s.len=real s.hi-real s.lo := real_sub _ _
  refine ⟨closed (by linarith [h.1]) (by linarith [h.2]),_,1,fun _ => 0,
    plus (exactI _) (half_mem (exactI _)),one prec,fun _ => iz,?_⟩
  simp [args]

theorem y_mem (h : t ∈ Set.Icc (0:ℝ) (real s.len)) (r : s.region t Y) (i : Axis) :
    Represents (s.args t Y) (s.Y i) (Y i) := by
  intro _
  have w : In (0,s.len) t := closed (by simpa using h.1) h.2
  have l := plus (center_mem (s := s) i w) (width_mem h r i)
  have e : s.alpha i t + (s.args t Y).e i = Y i := by simp [args]
  rw [e] at l
  refine ⟨l,_,_,fun j => if i=j then 1 else 0,center_mem i (half_mem (exactI _)),
    exactI _,?_,?_⟩
  · intro j
    by_cases m : i=j
    · simp only [Slab.Y,if_pos m]; exact one prec
    · simp only [Slab.Y,if_neg m]; exact iz
  · simp [args,ite_mul,alpha]
    ring

theorem certify {a : Form} {x : ℝ} (h : t ∈ Set.Icc (0:ℝ) (real s.len)) (r : s.region t Y)
    (e : Represents (s.args t Y) a x) (ok : a.ok = true) : In (s.certificate a) x := by
  obtain ⟨_,c,b,g,hc,hb,hg,e⟩ := e ok
  rw [e]
  exact plus (plus hc (show In (prod (sym s.mid.2) a.t) (b*(t-real s.len/2)) by
    rw [mul_comm]; exact times (shift_mem h) hb))
    (summation fun i => times (hg i) (width_mem h r i))

end Slab
end
end GeneralizedIntervalArithmetic.XorBridge
