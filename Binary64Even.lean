import Binary64Step

namespace GeneralizedIntervalArithmetic.Binary64Step
open Binary64 (Word)
open GradientOptimal (neighbor)

/-- A nearest finite value. If another numerical value is equally close,
the selected significand must be even. Signed zeros count as one value. -/
def NearestEven (x : ℝ) (w : Word) : Prop :=
  Binary64.real w = some (value w : ℝ) ∧
  ∀ v y, Binary64.real v = some y → y ≠ (value w : ℝ) →
    |x - (value w : ℝ)| ≤ |x - y| ∧
    (|x - (value w : ℝ)| = |x - y| → Binary64Format.significand w % 2 = 0)

/-- A subtraction of decoded parameters and scaled gradients has an
exact rational result. Include the midpoint only on the even side. -/
def checkEven (x : ℚ) (w : Word) : Bool :=
  if Binary64Format.significand w % 2 = 0 then
    match Binary64.decode (neighbor false w), Binary64.decode w,
        Binary64.decode (neighbor true w) with
    | some l, some a, some u => decide (l+a ≤ 2*x ∧ 2*x ≤ a+u)
    | _,_,_ => false
  else check (.point x) w

theorem checkEven_sound {x : ℚ} {w : Word} (hc : checkEven x w = true) :
    NearestEven x w := by
  unfold checkEven at hc
  split at hc
  · rename_i even
    split at hc <;> try contradiction
    rename_i l a u el ea eu
    have h := of_decide_eq_true hc
    have hw : Binary64.real w = some (a : ℝ) := by simp [Binary64.real,ea]
    have hl : Binary64.real (neighbor false w) = some (l : ℝ) := by simp [Binary64.real,el]
    have hu : Binary64.real (neighbor true w) = some (u : ℝ) := by simp [Binary64.real,eu]
    have lo : (l : ℝ) + a ≤ 2 * x := by exact_mod_cast h.1
    have hi : 2 * (x : ℝ) ≤ a + (u : ℝ) := by exact_mod_cast h.2
    unfold NearestEven
    rw [show value w = a by simp [value,ea]]
    refine ⟨hw,fun v y hv ne => ⟨?_,fun _ => even⟩⟩
    rcases lt_or_gt_of_ne ne with he | he
    · have hy : y ≤ (l : ℝ) := GradientOptimal.nearest hw hv hl he
      apply le_trans _ (le_abs_self ((x:ℝ)-y))
      rw [abs_le]
      constructor <;> linarith
    · have hy : (u : ℝ) ≤ y := GradientOptimal.nearest hw hv hu he
      apply le_trans _ (neg_le_abs ((x:ℝ)-y))
      rw [abs_le]
      constructor <;> linarith
  · obtain ⟨hw,hs⟩ := check_sound (x := (x:ℝ)) ⟨le_rfl,le_rfl⟩ hc
    exact ⟨hw,fun v y hv ne => ⟨(hs v y hv ne).le,fun h => ((hs v y hv ne).ne h).elim⟩⟩

def verifyEven (p : ℚ) (g : QInterval) (t : Trace) : Bool :=
  check (.point p) t.initial && check g t.gradient &&
    decide (Binary64.decode t.scaled = some (value t.gradient / 2)) &&
    checkEven (value t.initial - value t.scaled) t.updated

def ValidEven (p g : ℝ) (t : Trace) : Prop :=
  StrictNearest p t.initial ∧ StrictNearest g t.gradient ∧
    Binary64.real t.scaled = some ((1/2 : ℝ) * value t.gradient) ∧
    NearestEven ((value t.initial : ℝ) - (1/2 : ℝ) * value t.gradient) t.updated

theorem verifyEven_sound (p : ℚ) {b : QInterval} {d : ℝ} (hd : b.Contains d) {t : Trace}
    (hv : verifyEven p b t = true) : ValidEven p d t := by
  simp only [verifyEven,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hp,hg⟩,hs⟩,hr⟩ := hv
  refine ⟨check_sound ⟨le_rfl,le_rfl⟩ hp,check_sound hd hg,?_,?_⟩
  · simp [Binary64.real,hs,div_eq_mul_inv,mul_comm]
  · have he : value t.scaled = value t.gradient / 2 := by simp [value,hs]
    simpa [he,div_eq_mul_inv,mul_comm] using checkEven_sound hr

end GeneralizedIntervalArithmetic.Binary64Step
