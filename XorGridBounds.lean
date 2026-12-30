import XorGrid

namespace GeneralizedIntervalArithmetic.XorGrid

def Enc (p : ℕ) (a : I) (x : ℝ) :=
  (a.1:ℝ) ≤ x * scale p ∧ x * scale p ≤ (a.2:ℝ)

noncomputable def val (p : ℕ) (z : ℤ) : ℝ := z / (scale p : ℝ)

theorem pos (p : ℕ) : (0:ℝ) < scale p := by unfold scale; positivity

variable {p : ℕ} {a b : I} {x y : ℝ}

theorem ends (h : Enc p a x) : val p a.1 ≤ x ∧ x ≤ val p a.2 :=
  ⟨(div_le_iff₀ (pos p)).mpr h.1,(le_div_iff₀ (pos p)).mpr h.2⟩

theorem point (p : ℕ) (z : ℤ) : Enc p (pt z) (val p z) := by
  simp [Enc,pt,val, (pos p).ne']

theorem one (p : ℕ) : Enc p (pt (scale p)) 1 := by simp [Enc,pt]

theorem plus (ha : Enc p a x) (hb : Enc p b y) : Enc p (add a b) (x+y) := by
  simpa [Enc,add,add_mul] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem minus (ha : Enc p a x) (hb : Enc p b y) : Enc p (sub a b) (x-y) := by
  simpa [Enc,sub,sub_mul] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

private theorem down (z : ℤ) (d : ℕ) : ((z/(d:ℤ) : ℤ):ℝ) ≤ (z:ℝ)/d := by
  rw [← Rat.floor_intCast_div_natCast,← Rat.floor_cast (α := ℝ)]
  push_cast
  exact Int.floor_le _

private theorem up (z : ℤ) (d : ℕ) : (z:ℝ)/d ≤ ((-(-z/(d:ℤ)) : ℤ):ℝ) := by
  rw [← Rat.ceil_intCast_div_natCast,← Rat.ceil_cast (α := ℝ)]
  push_cast
  exact Int.le_ceil _

theorem halve (ha : Enc p a x) : Enc p (half a) (1/2*x) := by
  have l := down a.1 2
  have h := up a.2 2
  norm_num at l h
  unfold Enc half
  push_cast
  constructor <;> linarith [ha.1,ha.2]

theorem times (ha : Enc p a x) (hb : Enc p b y) : Enc p (mul p a b) (x*y) := by
  have h := four_products ha hb
  unfold Enc mul
  dsimp only
  constructor
  · refine (down _ _).trans ((div_le_iff₀ (pos p)).mpr ?_)
    push_cast
    convert h.1 using 1
    ring
  · refine le_trans ((le_div_iff₀ (pos p)).mpr ?_) (up _ _)
    push_cast
    convert h.2 using 1
    ring

def Dir (u : Bool) (r x : ℝ) := if u then x ≤ r else r ≤ x

theorem rounding (p : ℕ) (u : Bool) (z : ℤ) (d : ℕ) :
    Dir u (val p (rnd u z d)) (z / (d:ℝ) / scale p) := by
  cases u
  · exact div_le_div_of_nonneg_right (down z d) (pos p).le
  · exact div_le_div_of_nonneg_right (up z d) (pos p).le

theorem Dir.trans {u : Bool} {a b c : ℝ} (h : Dir u a b) (g : Dir u b c) : Dir u a c := by
  cases u
  · exact le_trans h g
  · exact le_trans g h

end GeneralizedIntervalArithmetic.XorGrid
