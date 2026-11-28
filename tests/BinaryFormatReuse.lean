import BinaryFormatReuse
import AuditPolicy

namespace GeneralizedIntervalArithmetic.BinaryFormatReuseChecks
open BinaryFormatReuse FormatDigits FiniteFormat

theorem half_min_subnormal : Repaired binary16 ((2:ℚ)^(-24:ℤ)) := by
  refine ⟨1,-14,by norm_num [Admitted,binary16,binary],by decide,by decide,Or.inl ?_⟩
  norm_num [eval,binary16,binary,shift]

theorem tiny_product : Repaired binary32 ((2:ℚ)^(-48:ℤ)) := by
  have h := binary16_product half_min_subnormal half_min_subnormal
  have he : (2:ℚ)^(-24:ℤ) * 2^(-24:ℤ) = 2^(-48:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    norm_num
  simpa only [he] using h

theorem half_maximum : Repaired binary16 65504 := by
  refine ⟨2047,15,by norm_num [Admitted,binary16,binary],by decide,by decide,Or.inl ?_⟩
  norm_num [eval,binary16,binary,shift]

theorem large_product : Repaired binary32 (65504*65504) :=
  binary16_product half_maximum half_maximum

theorem negative_zero_and_product : Repaired binary16 0 ∧ Repaired binary16 (-65504) ∧
    Repaired binary32 (-65504*65504) := by
  have hz : Repaired binary16 0 := by
    refine ⟨0,-14,by norm_num [Admitted,binary16,binary],by decide,by decide,Or.inl ?_⟩
    simp [eval]
  have hn : Repaired binary16 (-65504) := by
    refine ⟨2047,15,by norm_num [Admitted,binary16,binary],by decide,by decide,Or.inr ?_⟩
    norm_num [eval,binary16,binary,shift]
  exact ⟨hz,hn,binary16_product hn half_maximum⟩

theorem normal_transition : Repaired binary16 ((2:ℚ)^(-14:ℤ)) := by
  refine ⟨1024,-14,by norm_num [Admitted,binary16,binary],by decide,by decide,Or.inl ?_⟩
  norm_num [eval,binary16,binary,shift]

theorem decoded_large_product : ∃ w, Binary64.decode w = some (65504*65504) :=
  binary32_has_binary64_word large_product

end GeneralizedIntervalArithmetic.BinaryFormatReuseChecks
#audit_namespace GeneralizedIntervalArithmetic.BinaryFormatReuseChecks
