import Binary64Format

namespace GeneralizedIntervalArithmetic.BinaryFormatReuse
open FiniteFormat FormatDigits

/-- Reuses the repaired magnitude convention, including the minimum-exponent subnormals. -/
def binary (p : ℕ) (lo hi : ℤ) (hp : 0 < p) (he : lo ≤ hi) : Format :=
  ⟨2,p,lo,hi,by decide,hp,he⟩

def binary16 : Format := binary 11 (-14) 15 (by decide) (by decide)
def binary32 : Format := binary 24 (-126) 127 (by decide) (by decide)
def binary64 : Format := Binary64Format.format

/-- A coefficient-preserving inclusion; target exponents absorb the precision difference. -/
theorem include_format {F G : Format} (hr : F.radix = G.radix)
    (hp : F.precision ≤ G.precision)
    (hl : G.minExponent ≤ F.minExponent + shift G - shift F)
    (hu : F.maxExponent + shift G - shift F ≤ G.maxExponent)
    {q : ℚ} (hq : Repaired F q) : Repaired G q := by
  obtain ⟨n,e,hn,he,he',hq⟩ := hq
  have hn' : Admitted G n := by
    unfold Admitted at *
    rw [hr] at hn
    exact hn.trans_le (Nat.pow_le_pow_right (by have := G.radix_ge_two; omega) hp)
  refine ⟨n,e + shift G - shift F,hn',by omega,by omega,?_⟩
  have hv : eval G n (e + shift G - shift F) = eval F n e := by
    unfold eval
    rw [hr]
    congr 2; omega
  simpa only [hv] using hq

/-- Scaling a supplied presentation is exact if its shifted exponent stays in range. -/
theorem scale_presentation (F : Format) {n : ℕ} {e k : ℤ}
    (hn : Admitted F n) (hl : F.minExponent ≤ e+k) (hu : e+k ≤ F.maxExponent) :
    Repaired F (eval F n e * (F.radix:ℚ)^k) := by
  refine ⟨n,e+k,hn,hl,hu,Or.inl ?_⟩
  unfold eval
  have hb : (F.radix:ℚ) ≠ 0 := by have := F.radix_ge_two; positivity
  rw [mul_assoc, ← zpow_add₀ hb]
  congr 2; omega

/-- Product coefficients and exponent shifts supply an exact target presentation. -/
theorem product_format {F G H : Format} (hf : F.radix = H.radix)
    (hg : G.radix = H.radix) (hp : F.precision + G.precision ≤ H.precision)
    (hl : H.minExponent ≤ F.minExponent + G.minExponent - shift F - shift G + shift H)
    (hu : F.maxExponent + G.maxExponent - shift F - shift G + shift H ≤ H.maxExponent)
    {x y : ℚ} (hx : Repaired F x) (hy : Repaired G y) : Repaired H (x*y) := by
  obtain ⟨n,e,hn,he,he',hx⟩ := hx
  obtain ⟨m,f,hm,hf',hf'',hy⟩ := hy
  have hnm : Admitted H (n*m) := by
    unfold Admitted at *
    rw [hf] at hn
    rw [hg] at hm
    have hlt := Nat.mul_lt_mul_of_lt_of_lt hn hm
    rw [← pow_add] at hlt
    exact hlt.trans_le (Nat.pow_le_pow_right (by have := H.radix_ge_two; omega) hp)
  refine ⟨n*m,e+f-shift F-shift G+shift H,hnm,by omega,by omega,?_⟩
  have hv : eval H (n*m) (e+f-shift F-shift G+shift H) = eval F n e * eval G m f := by
    unfold eval
    rw [hf,hg,Nat.cast_mul]
    have hb : (H.radix:ℚ) ≠ 0 := by have := H.radix_ge_two; positivity
    rw [show e+f-shift F-shift G+shift H-shift H = (e-shift F)+(f-shift G) by omega,
      zpow_add₀ hb]
    ring
  rw [hv]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Every positive repaired value is at least one minimum-exponent unit. -/
theorem positive_minimum {F : Format} {q : ℚ} (hq : Repaired F q) (hp : 0 < q) :
    (F.radix:ℚ)^(F.minExponent-shift F) ≤ q := by
  obtain ⟨n,e,_,he,_,hq⟩ := hq
  rcases hq with rfl | rfl
  · have hn : 1 ≤ n := by
      by_contra hh
      have hz : n = 0 := by omega
      simp [hz,eval] at hp
    have hpow : (F.radix:ℚ)^(F.minExponent-shift F) ≤ (F.radix:ℚ)^(e-shift F) :=
      zpow_le_zpow_right₀ (by have := F.radix_ge_two; norm_cast; omega) (by omega)
    apply hpow.trans
    unfold eval
    have hc : (1:ℚ) ≤ n := by exact_mod_cast hn
    have hpos : 0 ≤ (F.radix:ℚ)^(e-shift F) := by have := F.radix_ge_two; positivity
    simpa using mul_le_mul_of_nonneg_right hc hpos
  · have := eval_nonnegative F n e
    linarith

theorem binary16_to_binary32 {q : ℚ} (h : Repaired binary16 q) : Repaired binary32 q :=
  include_format (by rfl) (by decide) (by norm_num [binary16,binary32,binary,shift])
    (by norm_num [binary16,binary32,binary,shift]) h

theorem binary32_to_binary64 {q : ℚ} (h : Repaired binary32 q) : Repaired binary64 q :=
  include_format (by rfl) (by decide) (by norm_num [binary32,binary64,binary,Binary64Format.format,shift])
    (by norm_num [binary32,binary64,binary,Binary64Format.format,shift]) h

theorem binary16_product {x y : ℚ} (hx : Repaired binary16 x) (hy : Repaired binary16 y) :
    Repaired binary32 (x*y) :=
  product_format (by rfl) (by rfl) (by decide)
    (by norm_num [binary16,binary32,binary,shift])
    (by norm_num [binary16,binary32,binary,shift]) hx hy

theorem binary32_has_binary64_word {q : ℚ} (h : Repaired binary32 q) :
    ∃ w, Binary64.decode w = some q :=
  (Binary64Format.repaired_iff_decode q).mp (binary32_to_binary64 h)

end GeneralizedIntervalArithmetic.BinaryFormatReuse
