import Binary64Format
import DirectedBackprop
import ExactSignProgram

namespace GeneralizedIntervalArithmetic.ExactSign
open Binary64 HardwareAddition HardwareIntervalOps ReluBackprop

def scale : ℚ := 2^1074

theorem scale_pos : 0 < scale := by unfold scale; positivity

/-- The integer used by the executable is the exact decoded value scaled
by a common positive denominator, including normals and signed zeros. -/
theorem units_exact {w : Word} {q : ℚ} (hw : decode w = some q) :
    ∃ k, units w = some k ∧ (k : ℚ) = q * scale := by
  have good : ¬ (w ≥ 2^64 ∨ exponent w = 2047) := by
    intro h
    have := (no_value_iff w).2 h
    rw [hw] at this
    contradiction
  have shift : Binary64Format.exponent w - FiniteFormat.shift Binary64Format.format +
      (1074 : ℕ) = ((exponent w - 1 : ℕ) : ℤ) := by
    rw [show FiniteFormat.shift Binary64Format.format = 52 by rfl]
    unfold Binary64Format.exponent
    split <;> omega
  have pow : (2 : ℚ) ^ (Binary64Format.exponent w - FiniteFormat.shift Binary64Format.format) *
      scale = 2 ^ (exponent w - 1) := by
    unfold scale
    rw [← zpow_natCast (2 : ℚ) 1074, ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), shift,
      zpow_natCast]
  rw [units, if_neg good]
  refine ⟨_, rfl, ?_⟩
  rw [Binary64Format.decode_formula hw, FormatDigits.eval]
  change _ = sign w * ((Binary64Format.significand w : ℚ) *
    (2 : ℚ) ^ (Binary64Format.exponent w - FiniteFormat.shift Binary64Format.format)) * scale
  rw [mul_assoc, mul_assoc, pow]
  unfold sign
  split <;> simp

variable {n : ℕ}

/-- Each endpoint computed by the integer traversal agrees exactly with
the rational affine reference after scaling by 2²¹⁴⁸. -/
theorem bounds_exact {W : Fin n → Word} {b : Word} {X : Fin n → Bounds Word}
    {w : Fin n → ℚ} {c : ℚ} {I : Fin n → QInterval}
    (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, decode (X i).lo = some (I i).lo ∧ decode (X i).hi = some (I i).hi) :
    ∃ Z, ExactSignProgram.bounds W b X = some Z ∧
      (Z.lo : ℚ) = (LinearModelInference.bounds w c I).lo * scale^2 ∧
      (Z.hi : ℚ) = (LinearModelInference.bounds w c I).hi * scale^2 := by
  induction n with
  | zero =>
    obtain ⟨k, hk, he⟩ := units_exact hb
    simp only [ExactSignProgram.bounds, hk, bind, pure, Option.bind]
    refine ⟨_, rfl, ?_, ?_⟩
    all_goals
      simp only [LinearModelInference.bounds, IntervalDotProduct.weightedBounds,
        IntervalDotProduct.bounds, QInterval.add, QInterval.point, Finset.univ_eq_empty,
        Finset.sum_empty, zero_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, he, sq, mul_assoc, scale]
  | succ n ih =>
    obtain ⟨Z, hZ, hlo, hhi⟩ := ih (W := fun i => W i.succ) (X := fun i => X i.succ)
      (w := fun i => w i.succ) (I := fun i => I i.succ) (fun i => hw i.succ) (fun i => hx i.succ)
    obtain ⟨k, hk, ek⟩ := units_exact (hw 0)
    obtain ⟨l, hl, el⟩ := units_exact (hx 0).1
    obtain ⟨u, hu, eu⟩ := units_exact (hx 0).2
    have hle : l ≤ u := by
      have h := mul_le_mul_of_nonneg_right (I 0).ordered scale_pos.le
      rw [← el, ← eu] at h
      exact_mod_cast h
    simp only [ExactSignProgram.bounds, hk, hl, hu, hZ, Option.bind_some, guard, hle, if_true,
      bind, pure, Option.bind]
    refine ⟨_, rfl, ?_, ?_⟩
    all_goals
      simp only [Int.cast_add, Int.cast_min, Int.cast_max, Int.cast_mul, ek, el, eu, hlo, hhi,
        LinearModelInference.bounds, IntervalDotProduct.weightedBounds, IntervalDotProduct.bounds,
        QInterval.add, QInterval.point, QInterval.mul, min_self, max_self, Fin.sum_univ_succ,
        add_assoc, add_mul, min_mul_of_nonneg _ _ (sq_nonneg scale),
        max_mul_of_nonneg _ _ (sq_nonneg scale)]
      ring_nf

/-- For a valid fixed row and box, recovery succeeds exactly for the
strict signs that hold at every real input, including the endpoints. -/
theorem certify_iff {W : Fin n → Word} {b : Word} {X : Fin n → Bounds Word}
    {w : Fin n → ℚ} {c : ℚ} {I : Fin n → QInterval}
    (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, decode (X i).lo = some (I i).lo ∧ decode (X i).hi = some (I i).hi)
    (active : Bool) :
    ExactSignProgram.certify W b X = some active ↔
      ∀ x, IntervalDotProduct.InBox I x → DirectedBackprop.SignSound
        (LinearModelInference.predict (fun i => (w i : ℝ)) c x) (some active) := by
  obtain ⟨Z, hz, hl, hu⟩ := bounds_exact hw hb hx
  let A := LinearModelInference.bounds w c I
  have hs : 0 < scale^2 := pow_pos scale_pos _
  have lo : 0 < Z.lo ↔ 0 < A.lo := by
    rw [← Int.cast_pos (R := ℚ), hl, mul_pos_iff_of_pos_right hs]
  have hi : Z.hi < 0 ↔ A.hi < 0 := by
    rw [← Int.cast_lt_zero (R := ℚ), hu]
    exact ⟨fun h => neg_of_mul_neg_left h hs.le, fun h => mul_neg_of_neg_of_pos h hs⟩
  obtain ⟨⟨xl, hxl, el⟩, ⟨xu, hxu, eu⟩⟩ := LinearModelInference.extrema w c I
  simp only [ExactSignProgram.certify, hz, bind, Option.bind, lo, hi]
  cases active
  · constructor
    · intro hr x h
      split at hr
      · cases hr
      split at hr
      · rename_i hn
        exact (LinearModelInference.sound w c h).2.trans_lt (by exact_mod_cast hn)
      · cases hr
    · intro h
      have hn : A.hi < 0 := by
        have hu' := h xu hxu
        rw [eu] at hu'
        change ((A.hi : ℚ) : ℝ) < 0 at hu'
        exact_mod_cast hu'
      rw [if_neg (not_lt_of_ge (A.ordered.trans hn.le)), if_pos hn]
  · constructor
    · intro hr x h
      split at hr
      · rename_i hp
        exact LinearModelInference.above_threshold w c (Rat.cast_pos.mpr hp) h
      · split at hr <;> cases hr
    · intro h
      have hp := h xl hxl
      rw [el] at hp
      change 0 < (A.lo : ℝ) at hp
      rw [if_pos (Rat.cast_pos.mp hp)]

private theorem decode_real {a : Word} {r : ℝ} (h : real a = some r) :
    ∃ q, decode a = some q ∧ (q : ℝ) = r :=
  by
    cases hd : decode a with
    | none => simp [real, hd] at h
    | some q => exact ⟨q, rfl, by simpa [real, hd] using h⟩

/-- Turn decoded input containment back into an exact rational box. -/
private theorem to_interval {J : Bounds Word} {x : ℝ} (h : Contains real J x) :
    ∃ I : QInterval, (decode J.lo = some I.lo ∧ decode J.hi = some I.hi) ∧ I.Contains x := by
  obtain ⟨l, u, hl, hu, hx, hy⟩ := h
  obtain ⟨a, ha, rfl⟩ := decode_real hl
  obtain ⟨b, hb, rfl⟩ := decode_real hu
  exact ⟨⟨a, b, Rat.cast_le.mp (hx.trans hy)⟩, ⟨ha, hb⟩, hx, hy⟩

theorem certify_sound {W : Fin n → Word} {b : Word} {X : Fin n → Bounds Word}
    {w x : Fin n → ℝ} {c : ℝ}
    (hw : ∀ i, real (W i) = some (w i)) (hb : real b = some c)
    (hx : ∀ i, Contains real (X i) (x i)) :
    DirectedBackprop.SignSound (LinearModelInference.predict w c x)
      (ExactSignProgram.certify W b X) := by
  choose I hI hin using fun i => to_interval (hx i)
  choose v hv he using fun i => decode_real (hw i)
  obtain ⟨d, hd, rfl⟩ := decode_real hb
  cases hr : ExactSignProgram.certify W b X with
  | none => trivial
  | some active =>
    rw [← funext he]
    exact (certify_iff hv hd hI active).mp hr x hin

/-- The native adapter supplies raw bits and the existing arithmetic contracts.
No extra assumption about the recovered sign is needed. -/
theorem run_encloses {F : Type} {h : ℕ} (bits : F → Word)
    {add mul sub : Bounds F → Bounds F → Option (Bounds F)}
    {mx : F → F → F} {lt : F → F → Bool} {zero : F}
    (ha : OpSound (real ∘ bits) add (· + ·)) (hm : OpSound (real ∘ bits) mul (· * ·))
    (hs : OpSound (real ∘ bits) sub (· - ·))
    (hmax : HardwareMultiplication.SelectSound (real ∘ bits) mx max)
    (hl : HardwareDivision.CompareSound (real ∘ bits) lt) (hz : real (bits zero) = some 0)
    {W : Fin h → Fin n → F} {B V : Fin h → F} {C T : F} {X : Fin n → Bounds F}
    {R : Fin h → DirectedBackpropProgram.Row F n} {D : Bounds F}
    (p : Params n h) (x : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j i, real (bits (W j i)) = some (p.1 j i))
    (hb : ∀ j, real (bits (B j)) = some (p.2.1 j))
    (hv : ∀ j, real (bits (V j)) = some (p.2.2.1 j))
    (hc : real (bits C) = some p.2.2.2)
    (hx : ∀ i, Contains (real ∘ bits) (X i) (x i))
    (ht : real (bits T) = some t)
    (hr : ExactSignProgram.run (m := Id) add mul sub mx lt zero bits W B V C X T =
      some (R, D)) :
    let g := gradient p x t
    HasFDerivAt (loss x t) (pairing g) p ∧
      (∀ j i, Contains (real ∘ bits) ((R j).dw i) (g.1 j i)) ∧
      (∀ j, Contains (real ∘ bits) (R j).db (g.2.1 j)) ∧
      (∀ j, Contains (real ∘ bits) (R j).dv (g.2.2.1 j)) ∧
      Contains (real ∘ bits) D g.2.2.2 := by
  have point {a : F} {r : ℝ} (h : real (bits a) = some r) :
      Contains (real ∘ bits) ⟨a, a⟩ r := ⟨r, r, h, h, le_rfl, le_rfl⟩
  unfold ExactSignProgram.run at hr
  refine DirectedBackprop.run_encloses ha hm hs hmax hl hz p x t
    (fun j i => point (hw j i)) (fun j => point (hb j)) (fun j => point (hv j))
    (point hc) hx (point ht) hr ?_
  intro j
  exact certify_sound (W := fun i => bits (W j i))
    (X := fun i => ⟨bits (X i).lo, bits (X i).hi⟩) (hw j) (hb j) hx

end GeneralizedIntervalArithmetic.ExactSign
