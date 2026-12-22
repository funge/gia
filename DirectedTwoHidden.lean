import DirectedTwoHiddenProgram
import ReluTwoHidden
import ExactSign

namespace GeneralizedIntervalArithmetic.DirectedTwoHidden
open HardwareAddition HardwareIntervalOps DirectedTwoHiddenProgram ReluTwoHidden
open DirectedBackprop (SignSound)

variable {F : Type} {decode : F → Option ℝ} {n h k : ℕ}
    {add mul sub : Bounds F → Bounds F → Option (Bounds F)}
    {mx : F → F → F} {lt : F → F → Bool} {zero : F} {cert : Certificate F}

def CertSound (decode : F → Option ℝ) (cert : Certificate F) : Prop :=
  ∀ {d : ℕ} {W : Fin d → F} {b : F} {X : Fin d → Bounds F} {w x : Fin d → ℝ} {c : ℝ},
    (∀ i, decode (W i) = some (w i)) → decode b = some c →
    (∀ i, Contains decode (X i) (x i)) →
    SignSound (LinearModelInference.predict w c x) (cert W b X)

theorem binary64_sound (bits : F → Binary64.Word) :
    CertSound (Binary64.real ∘ bits) (binary64 bits) := by
  intro d W b X w x c hw hb hx
  exact ExactSign.certify_sound (W := fun i => bits (W i))
    (X := fun i => ⟨bits (X i).lo, bits (X i).hi⟩) hw hb hx

private theorem singleton {a : F} {r : ℝ} (ha : decode a = some r) :
    Contains decode (point a) r := ⟨r, r, ha, ha, le_rfl, le_rfl⟩

theorem prepare_sound (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hmax : HardwareMultiplication.SelectSound decode mx max)
    (hl : HardwareDivision.CompareSound decode lt) (hz : decode zero = some 0)
    (hcert : CertSound decode cert)
    {W : Fin n → F} {b : F} {X : Fin n → Bounds F} {w x : Fin n → ℝ} {c : ℝ}
    {A : Bool × Bounds F} (hw : ∀ i, decode (W i) = some (w i)) (hb : decode b = some c)
    (hx : ∀ i, Contains decode (X i) (x i))
    (hr : prepare (m := Id) add mul mx lt zero cert W b X = some A) :
    let z := LinearModelInference.predict w c x
    SignSound z (some A.1) ∧ Contains decode A.2 (ReluNetworkInference.relu z) := by
  simp only [prepare, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P hp
  rw [DirectedRelu.affine_id] at hp
  have he := LinearModelInference.run_encloses ha hm hz
    (fun i => singleton (hw i)) hx (singleton hb) hp
  have hs := DirectedBackprop.resolve_sound hl hz he
    (recover := fun _ => cert W b X) (hcert hw hb hx)
  split at hr <;> try contradiction
  rename_i active hact
  rw [hact] at hs
  cases Option.some.inj hr
  cases active
  · have hn : LinearModelInference.predict w c x < 0 := hs
    exact ⟨hs, by simpa [ReluNetworkInference.relu, max_eq_left hn.le] using singleton hz⟩
  · exact ⟨hs, DirectedRelu.relu_select_sound hmax hz he⟩

theorem backward_sound (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hz : decode zero = some 0) {X : Fin n → Bounds F} {x : Fin n → ℝ} {active : Bool}
    {D : Fin k → Bounds F} {col : Fin k → F} {δ u : Fin k → ℝ} {z : ℝ} {R : FirstRow F n}
    (hx : ∀ i, Contains decode (X i) (x i)) (hs : SignSound z (some active))
    (hd : ∀ l, Contains decode (D l) (δ l)) (hu : ∀ l, decode (col l) = some (u l))
    (hr : backward (m := Id) add mul zero X active D col = some R) :
    let db := (∑ l, δ l * u l) * ReluBackprop.mask z
    z ≠ 0 ∧ (∀ i, Contains decode (R.dw i) (db * x i)) ∧ Contains decode R.db db := by
  cases active
  · have hn : z < 0 := hs
    cases Option.some.inj (show some (⟨fun _ => point zero, point zero⟩ : FirstRow F n) =
      some R from hr)
    simp only [ReluBackprop.mask, if_neg (not_lt_of_ge hn.le), mul_zero, zero_mul]
    exact ⟨hn.ne, fun _ => singleton hz, singleton hz⟩
  · have hp : 0 < z := hs
    simp only [backward, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure] at hr
    split at hr <;> try contradiction
    rename_i db hdb
    split at hr <;> try contradiction
    rename_i dw hdw
    cases Option.some.inj hr
    have he := DirectedDotProduct.run_encloses ha hm hz hd (fun l => singleton (hu l)) hdb
    simp only [ReluBackprop.mask, if_pos hp, mul_one]
    exact ⟨hp.ne', fun i => hm _ _ _ _ _ (DirectedRelu.collect_sound hdw i) he (hx i), he⟩

/-- A successful pass certifies strict signs in both layers and encloses all
six blocks of the exact derivative at every admitted input. Use binary64_sound
for the native sign fallback. The arithmetic contracts assert containment only. -/
theorem run_encloses (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hs : OpSound decode sub (· - ·)) (hmax : HardwareMultiplication.SelectSound decode mx max)
    (hl : HardwareDivision.CompareSound decode lt) (hz : decode zero = some 0)
    (hcert : CertSound decode cert)
    {W : Fin h → Fin n → F} {b : Fin h → F} {U : Fin k → Fin h → F}
    {d v : Fin k → F} {c T : F} {X : Fin n → Bounds F} {G : Grad F n h k}
    (p : Params n h k) (x : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j i, decode (W j i) = some (p.1.1 j i))
    (hb : ∀ j, decode (b j) = some (p.1.2 j))
    (hu : ∀ l j, decode (U l j) = some (p.2.1 l j))
    (hd : ∀ l, decode (d l) = some (p.2.2.1 l))
    (hv : ∀ l, decode (v l) = some (p.2.2.2.1 l))
    (hc : decode c = some p.2.2.2.2)
    (hx : ∀ i, Contains decode (X i) (x i)) (ht : decode T = some t)
    (hr : run (m := Id) add mul sub mx lt zero cert W b U d v c X T = some G) :
    let g := gradient p x t
    HasFDerivAt (loss x t) (pairing g) p ∧
      (∀ j i, Contains decode ((G.1 j).dw i) (g.1.1 j i)) ∧
      (∀ j, Contains decode (G.1 j).db (g.1.2 j)) ∧
      (∀ l j, Contains decode ((G.2.1 l).dw j) (g.2.1 l j)) ∧
      (∀ l, Contains decode (G.2.1 l).db (g.2.2.1 l)) ∧
      (∀ l, Contains decode (G.2.1 l).dv (g.2.2.2.1 l)) ∧
      Contains decode G.2.2 g.2.2.2.2 := by
  simp only [run, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i A hA
  have first := fun j => prepare_sound ha hm hmax hl hz hcert (hw j) (hb j) hx
    (DirectedRelu.collect_sound hA j)
  have hH : ∀ j, Contains decode (A j).2 (firstActivation p x j) := fun j => (first j).2
  split at hr <;> try contradiction
  rename_i R E hR
  obtain ⟨hne, hU, hD, hV, hC⟩ := DirectedBackprop.run_certifies ha hm hs hmax hl hz
    p.2 (firstActivation p x) t (fun l j => singleton (hu l j)) (fun l => singleton (hd l))
    (fun l => singleton (hv l)) (singleton hc) hH (singleton ht) hR
    (fun l => hcert (hu l) (hd l) hH)
  split at hr <;> try contradiction
  rename_i L hL
  cases Option.some.inj hr
  have back := fun j => backward_sound ha hm hz hx (first j).1 hD (fun l => hu l j)
    (DirectedRelu.collect_sound hL j)
  exact ⟨hasFDerivAt_loss p x t (fun j => (back j).1) hne, fun j => (back j).2.1,
    fun j => (back j).2.2, hU, hD, hV, hC⟩

end GeneralizedIntervalArithmetic.DirectedTwoHidden
