import SigmoidXorStep

namespace GeneralizedIntervalArithmetic.XorLossComparison
open SigmoidXorStep
open Binary64Step (value)

private theorem decoded {w : ℕ} {x : ℝ} (h : Binary64.real w = some x) :
    (value w : ℝ) = x := by
  cases e : Binary64.decode w <;> simp [Binary64.real,value,e] at *
  exact h

private theorem endpoints {a : ℕ × ℕ} {x : ℝ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x}) :
    (value a.1 : ℝ) ≤ x ∧ x ≤ (value a.2 : ℝ) := by
  obtain ⟨l,u,hl,hu,hx,_⟩ := ha
  rw [decoded hl, decoded hu]
  exact hx (Set.mem_singleton x)

-- Only use these rational comparisons with independently certified endpoints.
def within (l u : ℚ) (a b : ℕ × ℕ) : Bool :=
  decide (l < value a.1 - value b.2 ∧ value a.2 - value b.1 < u)

theorem within_sound {a b : ℕ × ℕ} {x y : ℝ} {l u : ℚ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x})
    (hb : GradientOptimal.Tightest ⟨b.1,b.2⟩ {y}) (h : within l u a b = true) :
    (l : ℝ) < x-y ∧ x-y < (u : ℝ) := by
  obtain ⟨al,au⟩ := endpoints ha
  obtain ⟨bl,bu⟩ := endpoints hb
  simp only [within,decide_eq_true_eq] at h
  constructor
  · refine lt_of_lt_of_le ?_ (sub_le_sub al bu)
    exact_mod_cast h.1
  · refine lt_of_le_of_lt (sub_le_sub au bl) ?_
    exact_mod_cast h.2

def close := within (-5/10^17) (5/10^17)

private theorem agrees {a b : ℕ × ℕ} {x y : ℝ}
    (ha : GradientOptimal.Tightest ⟨a.1,a.2⟩ {x})
    (hb : GradientOptimal.Tightest ⟨b.1,b.2⟩ {y}) (h : close a b = true) :
    |x-y| < 5/10^17 := by
  rw [abs_lt]
  simpa [neg_div] using within_sound ha hb (l := -5/10^17) (u := 5/10^17) h

theorem differences {a b : LossWords} {x y z t : ℝ}
    (ha : Tight a x y) (hb : Tight b z t)
    (h : (close a.1 b.1 && close a.2.1 b.2.1) = true) :
    |x-z| < 5/10^17 ∧ |y-t| < 5/10^17 := by
  simp only [Bool.and_eq_true] at h
  exact ⟨agrees ha.1 hb.1 h.1,agrees ha.2.1 hb.2.1 h.2⟩

/-- Translate certified bounds for the initial loss and decrease
into a relative reduction, in parts per million. -/
theorem relative (m n : ℕ) {a : LossWords} {x y : ℝ} (ha : Tight a x y)
    (h : 0 < value a.1.1 ∧ m * value a.1.2 < 1000000 * value a.2.2.1 ∧
      1000000 * value a.2.2.2 < n * value a.1.1) :
    m/1000000 < (x-y)/x ∧ (x-y)/x < n/1000000 := by
  obtain ⟨l,u⟩ := endpoints (a := a.1) ha.1
  obtain ⟨p,q⟩ := endpoints (a := a.2.2) ha.2.2
  have hl : (m:ℝ) * value a.1.2 < 1000000 * value a.2.2.1 := by exact_mod_cast h.2.1
  have hu : 1000000 * (value a.2.2.2 : ℝ) < (n:ℝ) * value a.1.1 := by exact_mod_cast h.2.2
  have hx : 0 < x := lt_of_lt_of_le (by exact_mod_cast h.1) l
  rw [lt_div_iff₀ hx,div_lt_iff₀ hx]
  constructor <;> linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end GeneralizedIntervalArithmetic.XorLossComparison
