import XorPeakGrid
import XorScaledDescent
import XorTenThousand

namespace GeneralizedIntervalArithmetic.XorPeak
open XorGrid
open XorFast (Q)
open SigmoidIteration (model)
open SigmoidXorStep (L)
open XorScaledDescent (scaled)

def Turn (i : ℕ) : Prop :=
  if i < peak then scaled i < scaled (i+1) else scaled (i+1) < scaled i

def Band (a b : ℕ) := ∀ i, a ≤ i → i < b → Turn i

theorem Band.join {a b c : ℕ} (x : Band a b) (y : Band b c) : Band a c := by
  intro i ha hc
  rcases lt_or_ge i b with h|h
  · exact x i ha h
  · exact y i h hc

private theorem sep {a b : I} {x y : ℝ} {i j : ℕ} (hx : Enc Q a x) (hy : Enc Q b y)
    (h : (i:ℤ)*a.2 < (j:ℤ)*b.1) : (i:ℝ)*x < (j:ℝ)*y := by
  have l : (i:ℝ)*a.2 < (j:ℝ)*b.1 := by exact_mod_cast h
  apply lt_of_mul_lt_mul_right _ (pos Q).le
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg i)).trans_lt
    (l.trans_le (mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg j)))

theorem compare_sound {s : Five I} {i : ℕ} (hs : Covers Q s (model i))
    (h : compareAt i (loss s) (loss (next s)) = true) : Turn i := by
  have ha : Enc Q (loss s) (L (model i)) := (XorFast.batch hs).1
  have hb : Enc Q (loss (next s)) (L (model (i+1))) :=
    (XorFast.batch (XorFast.update hs)).1
  unfold Turn scaled
  unfold compareAt at h
  split <;> rename_i k
  · apply sep ha hb
    simpa [k] using h
  · apply sep hb ha
    simpa [k] using h

theorem check_sound {m i : ℕ} {s t : Five I} (hs : Covers Q s (model i))
    (h : check i s t m = true) : Covers Q t (model (i+m)) ∧ Band i (i+m) := by
  induction m generalizing s i with
  | zero =>
    simp only [check,decide_eq_true_eq] at h
    exact ⟨h ▸ hs,by intro j h₁ h₂; omega⟩
  | succ m ih =>
    rw [check,Bool.and_eq_true] at h
    have ht : Covers Q (next s) (model (i+1)) := XorFast.update hs
    obtain ⟨e,u⟩ := ih ht h.2
    rw [show i+1+m = i+(m+1) by omega] at u e
    refine ⟨e,?_⟩
    intro j hi hj
    rcases hi.eq_or_lt with rfl|lt
    · exact compare_sound hs h.1
    · exact u j lt hj

theorem Linked.sound {i width : ℕ} {s : Five I} (h : Linked i s width)
    (hs : Covers Q s (model i)) (hw : 0 < width) : Band i (i+8*width*10) := by
  obtain ⟨rows,h⟩ := h
  let f := atBlock s width rows
  have single (k : ℕ) (hk : k < 8*width) :
      check (i+10*k) (f k) (f (k+1)) 10 = true := by
    have u := h ⟨k/width,(Nat.div_lt_iff_lt_mul hw).mpr hk⟩ ⟨k%width,Nat.mod_lt _ hw⟩
    dsimp only at u
    rw [Nat.div_add_mod' k width] at u
    exact u
  have walk (k : ℕ) (hk : k ≤ 8*width) :
      Covers Q (f k) (model (i+10*k)) ∧ Band i (i+10*k) := by
    induction k with
    | zero => exact ⟨by simpa [f,atBlock] using hs,by intro j h₁ h₂; omega⟩
    | succ k ih =>
      obtain ⟨e,b⟩ := ih (by omega)
      obtain ⟨u,v⟩ := check_sound e (single k hk)
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ⟨u,b.join v⟩
  rw [Nat.mul_comm (8*width)]
  exact (walk _ le_rfl).2

private theorem shrink_sound {a : I} {x : ℝ} (h : Enc realBits a x) :
    Enc Q (shrink realBits a) x := by
  have eq : (scale realBits:ℝ) = (scale Q:ℝ)*scale (realBits-Q) := by
    rw [← Nat.cast_mul]
    unfold scale
    rw [← pow_add,Nat.add_sub_of_le (show Q ≤ realBits by decide)]
  have hv (z : ℤ) : val Q (rnd false z (scale (realBits-Q))) ≤ val realBits z ∧
      val realBits z ≤ val Q (rnd true z (scale (realBits-Q))) := by
    unfold val
    rw [eq,mul_comm (scale Q:ℝ),← div_div]
    exact ⟨rounding Q false z _,rounding Q true z _⟩
  obtain ⟨l,r⟩ := ends h
  exact ⟨(div_le_iff₀ (pos Q)).mp ((hv _).1.trans l),
    (le_div_iff₀ (pos Q)).mp (r.trans (hv _).2)⟩

theorem early_sound (k : ℕ) (hk : k ≤ 1000) : Covers Q (early k) (model (k*10)) := by
  have h := XorTenThousand.enclosed (k*10)
  rw [(XorTenThousand.linked k hk).1] at h
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨fun i => shrink_sound (a i),fun i => shrink_sound (b i),
    shrink_sound c,shrink_sound d,shrink_sound e⟩

theorem late_sound {s : State} {i : ℕ} (h : XorFast.replay XorFast.init s i = true) :
    Covers Q (late s) (model i) := by
  have u := XorHundredThousand.enclosed i
  rw [XorHundredThousand.history,(XorFast.replay_sound h).1] at u
  obtain ⟨a,b,c,d,e⟩ := u
  exact ⟨fun j => XorFast.shrink_sound (a j),fun j => XorFast.shrink_sound (b j),
    XorFast.shrink_sound c,XorFast.shrink_sound d,XorFast.shrink_sound e⟩

end GeneralizedIntervalArithmetic.XorPeak
