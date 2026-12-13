import GradientLine
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientLineChecks
open GradientLine GradientWidth

noncomputable def identity (target : ℚ) : Line 1 1 1 :=
  ⟨fun _ => ⟨1,2⟩, fun _ _ => 1, fun _ => 0, fun _ _ => 1,
    fun _ => 0, fun _ => 1, 0, target⟩

noncomputable def pair (I : QInterval) := (I.lo, I.hi)

noncomputable def weight (target : ℚ) (depth : ℕ) :=
  ((identity target).enclose? (.weight₁ 0 0) depth).map pair

theorem midpoint :
    weight 3 0 = some (-4, -1) ∧ weight 3 1 = some (-9/4, -2) := by decide +kernel

/-- The vertex is at parameter 5/8. Two bisections move it to a cell midpoint. -/
theorem off_center :
    weight (13/4) 0 = some (-9/2, -5/4) ∧
    weight (13/4) 1 = some (-11/4, -9/4) ∧
    weight (13/4) 2 = some (-43/16, -9/4) ∧
    weight (13/4) 3 = some (-169/64, -9/4) := by decide +kernel

private theorem pair_inj {I J : QInterval} (h : pair I = pair J) : I = J := by
  cases I
  cases J
  simp [pair] at h
  simp [h]

theorem attained : Exact (Set.Icc (0:ℝ) 1) ((identity (13/4)).coeff (.weight₁ 0 0))
    ⟨-169/64, -9/4, by norm_num⟩ := by
  have h := (identity (13/4)).exact_range (by decide +kernel) (.weight₁ 0 0)
  let f := (identity (13/4)).factors (.weight₁ 0 0)
  have e : GradientProduct.range f.1 f.2 = ⟨-169/64, -9/4, by norm_num⟩ := by
    apply pair_inj
    unfold f
    decide +kernel
  rw [← e]
  exact h

open DiscreteDemotion

private theorem represented (I : QInterval) (l u : Binary64.Word)
    (hl : l < 2^64) (hu : u < 2^64)
    (dl : Binary64.decode l = some I.lo) (du : Binary64.decode u = some I.hi) :
    Rounded binaryValues I I :=
  ⟨(mem_binaryValues _).mpr ⟨l, hl, dl⟩, (mem_binaryValues _).mpr ⟨u, hu, du⟩,
    (decoded_fixed dl).1, (decoded_fixed du).2⟩

/-- Both the optimal and independent pairs are exactly representable.
All 183/64 of the excess width here is already present before rounding. -/
theorem attribution :
    let A : QInterval := ⟨-169/64, -9/4, by norm_num⟩
    let C : QInterval := ⟨-9/2, -5/4, by norm_num⟩
    Rounded binaryValues A A ∧ Rounded binaryValues C C ∧
      width C - width A = 183/64 ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, C.Contains ((identity (13/4)).coeff (.weight₁ 0 0) t) := by
  refine ⟨represented _ 0xc005200000000000 0xc002000000000000 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), represented _ 0xc012000000000000
    0xbff4000000000000 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    by norm_num [width], ?_⟩
  intro t ht
  obtain ⟨hl, hu⟩ := attained.encloses t ht
  norm_num [QInterval.Contains] at hl hu ⊢
  constructor <;> linarith

noncomputable def duplicate : Line 1 1 2 :=
  ⟨fun _ => ⟨1,2⟩, fun _ _ => 1, fun _ => 0, fun _ _ => 1, fun _ => 0,
    fun l => if l = 0 then 1 else -1, 1, 0⟩

theorem cancel : (duplicate.enclose? (.bias₁ 0) 1).map pair = some (0, 0) := by decide +kernel

noncomputable def difference (c : ℚ) : Line 1 2 1 :=
  ⟨fun _ => ⟨1,2⟩, fun _ _ => 1, fun _ => 0,
    fun _ j => if j = 0 then 1 else -1, fun _ => c, fun _ => 1, 0, 1⟩

theorem recovered_and_zero :
    ((difference (1/2)).enclose? .bias 1).map pair = some (-1/2, -1/2) ∧
    ((difference 0).enclose? .bias 1).isNone = true := by decide +kernel

theorem reject_kinks :
    ({ identity 3 with X := fun _ => ⟨-1,1⟩ }.enclose? .bias 2).isNone = true ∧
    ({ identity 3 with d := fun _ => -1 }.enclose? .bias 1).isNone = true := by decide +kernel

theorem product_controls :
    pair (GradientProduct.range ⟨0,1⟩ ⟨1,0⟩) = (0,1/4) ∧
    pair (GradientProduct.range ⟨-3,-3⟩ ⟨-1,1⟩) = (-3,3) ∧
    pair (GradientProduct.range ⟨2,3⟩ ⟨2,3⟩) = (4,9) ∧
    pair (GradientProduct.range ⟨3,2⟩ ⟨3,2⟩) = (4,9) := by decide +kernel

end GeneralizedIntervalArithmetic.GradientLineChecks
#audit_namespace GeneralizedIntervalArithmetic.GradientLineChecks
