import DiscreteDemotion
import BasicIntervalOps

namespace GeneralizedIntervalArithmetic.GradientWidth
open DiscreteDemotion

def width (I : QInterval) : ℚ := I.hi - I.lo

def Inside (I J : QInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem width_mono {I J : QInterval} (h : Inside I J) : width I ≤ width J :=
  sub_le_sub h.2 h.1

/-- The two endpoints are attained, possibly at different inputs. -/
structure Exact {α : Type} (S : Set α) (g : α → ℝ) (I : QInterval) : Prop where
  encloses : ∀ x ∈ S, I.Contains (g x)
  lower : ∃ x ∈ S, g x = I.lo
  upper : ∃ x ∈ S, g x = I.hi

theorem Exact.least {α : Type} {S : Set α} {g : α → ℝ} {A C : QInterval}
    (h : Exact S g A) (hc : ∀ x ∈ S, C.Contains (g x)) : Inside A C := by
  obtain ⟨l, hl, el⟩ := h.lower
  obtain ⟨u, hu, eu⟩ := h.upper
  exact ⟨Rat.cast_le.mp ((hc l hl).1.trans_eq el), Rat.cast_le.mp (eu.symm.trans_le (hc u hu).2)⟩

/-- Round a rational enclosure outward exactly once in the given finite format. -/
structure Rounded (F : Finset ℚ) (I R : QInterval) : Prop where
  lo_mem : R.lo ∈ F
  hi_mem : R.hi ∈ F
  lower : down F ((I.lo : ℝ) : EReal) = ((R.lo : ℝ) : EReal)
  upper : up F ((I.hi : ℝ) : EReal) = ((R.hi : ℝ) : EReal)

variable {F : Finset ℚ} {A B C D E : QInterval}

theorem Rounded.encloses (r : Rounded F A B) : Inside A B := by
  have l := (down_spec F ((A.lo : ℝ) : EReal)).2
  have u := (up_spec F ((A.hi : ℝ) : EReal)).2
  rw [r.lower] at l
  rw [r.upper] at u
  exact ⟨Rat.cast_le.mp (EReal.coe_le_coe_iff.mp l), Rat.cast_le.mp (EReal.coe_le_coe_iff.mp u)⟩

theorem Rounded.least (r : Rounded F A B) (hl : D.lo ∈ F) (hu : D.hi ∈ F)
    (h : Inside A D) : Inside B D := by
  have l := down_greatest ((mem_endpoints F ((D.lo : ℝ) : EReal)).mpr
    (.inr (.inr ⟨_, hl, rfl⟩))) (EReal.coe_le_coe_iff.mpr (Rat.cast_le.mpr h.1))
  have u := up_least ((mem_endpoints F ((D.hi : ℝ) : EReal)).mpr
    (.inr (.inr ⟨_, hu, rfl⟩))) (EReal.coe_le_coe_iff.mpr (Rat.cast_le.mpr h.2))
  rw [r.lower] at l
  rw [r.upper] at u
  exact ⟨Rat.cast_le.mp (EReal.coe_le_coe_iff.mp l), Rat.cast_le.mp (EReal.coe_le_coe_iff.mp u)⟩

/-- A = exact range, C = rational interval evaluation, D = observed directed
result. B and E round A and C once. C inside D must be checked separately.
Mere containment of the true gradient by D does not imply that premise. -/
theorem account {α : Type} {S : Set α} {g : α → ℝ}
    (ha : Exact S g A) (hc : ∀ x ∈ S, C.Contains (g x))
    (hb : Rounded F A B) (he : Rounded F C E)
    (hl : D.lo ∈ F) (hu : D.hi ∈ F) (hcd : Inside C D) :
    0 ≤ width B - width A ∧ 0 ≤ width E - width B ∧ 0 ≤ width D - width E ∧
    width D = width A + (width B - width A) + (width E - width B) + (width D - width E) ∧
    0 ≤ width C - width A ∧ 0 ≤ width D - width C := by
  have hac := ha.least hc
  have hae : Inside A E := ⟨he.encloses.1.trans hac.1, hac.2.trans he.encloses.2⟩
  exact ⟨sub_nonneg.mpr (width_mono hb.encloses),
    sub_nonneg.mpr (width_mono (hb.least he.lo_mem he.hi_mem hae)),
    sub_nonneg.mpr (width_mono (he.least hl hu hcd)), by ring,
    sub_nonneg.mpr (width_mono hac), sub_nonneg.mpr (width_mono hcd)⟩

end GeneralizedIntervalArithmetic.GradientWidth
