import ReluNetworkInference
import DirectedReluProgram

namespace GeneralizedIntervalArithmetic.DirectedRelu
open HardwareAddition HardwareIntervalOps

theorem collect_sound {A : Type} {h : Nat} {f : Fin h → Option A}
    {H : Fin h → A} (hr : DirectedReluProgram.collect (m := Id) f = some H) :
    ∀ j, f j = some (H j) := by
  induction h with
  | zero => intro j; exact Fin.elim0 j
  | succ h ih =>
    simp only [DirectedReluProgram.collect] at hr
    cases he : f 0 with
    | none => simp [he] at hr
    | some a =>
      cases ht : DirectedReluProgram.collect (m := Id) (fun i : Fin h => f i.succ) with
      | none => simp [he, ht] at hr
      | some as =>
        have hsome : some (Fin.cases a as) = some H := by simpa only [he, ht] using hr
        have hh := Option.some.inj hsome
        subst H
        exact Fin.cases (by simpa using he) (fun j => by
          simpa using ih ht j)

theorem relu_select_sound {F : Type} {decode : F → Option ℝ} {mx : F → F → F}
    (hs : HardwareMultiplication.SelectSound decode mx max)
    {zero : F} (hz : decode zero = some 0) {I : Bounds F} {x : ℝ}
    (hx : Contains decode I x) :
    Contains decode ⟨mx zero I.lo, mx zero I.hi⟩ (ReluNetworkInference.relu x) := by
  obtain ⟨l,u,hl,hu,hle,hue⟩ := hx
  exact ⟨max 0 l, max 0 u, hs _ _ _ _ hz hl, hs _ _ _ _ hz hu,
    max_le_max_left 0 hle, max_le_max_left 0 hue⟩

theorem affine_id {F : Type} (add mul : Bounds F → Bounds F → Option (Bounds F))
    (zero : F) {n : Nat} (W X : Fin n → Bounds F) (B : Bounds F) :
    DirectedReluProgram.affine (m := Id) add mul zero W X B =
      LinearModelInference.run add mul zero W X B := by
  unfold DirectedReluProgram.affine LinearModelInference.run DirectedDotProduct.run DirectedDotProduct.loop DirectedDotProductProgram.run
  cases DirectedDotProductProgram.loop (m := Id) add mul ⟨zero,zero⟩ W X <;> rfl

/-- The stored bounds contain every exact preactivation and the output. -/
theorem forward_encloses {F : Type} {decode : F → Option ℝ}
    {add mul : Bounds F → Bounds F → Option (Bounds F)} {mx : F → F → F}
    (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hs : HardwareMultiplication.SelectSound decode mx max)
    {zero : F} (hz : decode zero = some 0) {n h : Nat}
    {W : Fin h → Fin n → Bounds F} {B V : Fin h → Bounds F}
    {P : Fin h → Bounds F} {C O : Bounds F} {X : Fin n → Bounds F}
    (w : Fin h → Fin n → ℝ) (b v : Fin h → ℝ) (c : ℝ) (x : Fin n → ℝ)
    (hw : ∀ j i, Contains decode (W j i) (w j i))
    (hb : ∀ j, Contains decode (B j) (b j))
    (hv : ∀ j, Contains decode (V j) (v j))
    (hc : Contains decode C c) (hx : ∀ i, Contains decode (X i) (x i))
    (hr : DirectedReluProgram.forward (m := Id) add mul mx zero W B V C X = some (P, O)) :
    (∀ j, Contains decode (P j) (LinearModelInference.predict (w j) (b j) x)) ∧
    Contains decode O (LinearModelInference.predict v c (fun j =>
      ReluNetworkInference.relu (LinearModelInference.predict (w j) (b j) x))) := by
  simp only [DirectedReluProgram.forward, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i Z hzrows
  split at hr <;> try contradiction
  rename_i Y hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  have rows : ∀ j, Contains decode (Z j) (LinearModelInference.predict (w j) (b j) x) := by
    intro j
    have hj := collect_sound hzrows j
    rw [affine_id] at hj
    exact LinearModelInference.run_encloses ha hm hz (hw j) hx (hb j) hj
  rw [affine_id] at hy
  exact ⟨rows, LinearModelInference.run_encloses ha hm hz hv
    (fun j => relu_select_sound hs hz (rows j)) hc hy⟩

/-- A successful observed directed pass encloses the exact-real fixed network
for every admitted input. This theorem does not verify the native externs. -/
theorem run_encloses {F : Type} {decode : F → Option ℝ}
    {add mul : Bounds F → Bounds F → Option (Bounds F)} {mx : F → F → F}
    (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hs : HardwareMultiplication.SelectSound decode mx max)
    {zero : F} (hz : decode zero = some 0) {n h : Nat}
    {W : Fin h → Fin n → Bounds F} {B V : Fin h → Bounds F}
    {C O : Bounds F} {X : Fin n → Bounds F}
    (w : Fin h → Fin n → ℚ) (b v : Fin h → ℚ) (c : ℚ) (x : Fin n → ℝ)
    (hw : ∀ j i, Contains decode (W j i) (w j i : ℝ))
    (hb : ∀ j, Contains decode (B j) (b j : ℝ))
    (hv : ∀ j, Contains decode (V j) (v j : ℝ))
    (hc : Contains decode C (c : ℝ)) (hx : ∀ i, Contains decode (X i) (x i))
    (hr : DirectedReluProgram.run (m := Id) add mul mx zero W B V C X = some O) :
    Contains decode O (ReluNetworkInference.predict w b v c x) := by
  simp only [DirectedReluProgram.run, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P Y hy
  cases Option.some.inj hr
  exact (forward_encloses ha hm hs hz (fun j i => w j i) (fun j => b j)
    (fun j => v j) c x hw hb hv hc hx hy).2

end GeneralizedIntervalArithmetic.DirectedRelu
