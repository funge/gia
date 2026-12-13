import ReluBackprop
import DirectedRelu
import DirectedBackpropProgram
import HardwareDivision

namespace GeneralizedIntervalArithmetic.DirectedBackprop
open HardwareAddition HardwareIntervalOps DirectedBackpropProgram ReluBackprop

variable {F : Type} {decode : F → Option ℝ} {n h : Nat}
    {add mul sub : Bounds F → Bounds F → Option (Bounds F)}
    {mx : F → F → F} {lt : F → F → Bool} {zero : F}

/-- An absent certificate makes no assertion. Both signs are strict. -/
def SignSound (z : ℝ) : Option Bool → Prop
  | some true => 0 < z
  | some false => z < 0
  | none => True

theorem resolve_sound (hl : HardwareDivision.CompareSound decode lt)
    (hz : decode zero = some 0) {P : Bounds F} {z : ℝ}
    (hp : Contains decode P z) {recover : Unit → Option Bool}
    (hs : SignSound z (recover ())) :
    SignSound z (resolve lt zero P recover) := by
  obtain ⟨l, u, hlow, hupp, hle, hue⟩ := hp
  unfold resolve
  split
  · rename_i hpos
    exact ((hl _ _ _ _ hz hlow).mp hpos).trans_le hle
  split
  · rename_i hneg
    exact hue.trans_lt ((hl _ _ _ _ hupp hz).mp hneg)
  exact hs

theorem row_encloses (hm : OpSound decode mul (· * ·))
    (hl : HardwareDivision.CompareSound decode lt) (hz : decode zero = some 0)
    {X : Fin n → Bounds F} {x : Fin n → ℝ} {E V P : Bounds F} {e v z : ℝ}
    {R : Row F n} (hx : ∀ i, Contains decode (X i) (x i))
    (he : Contains decode E e) (hv : Contains decode V v) (hp : Contains decode P z)
    {recover : Unit → Option Bool}
    (hr : backwardRow (m := Id) mul lt zero X E V P recover = some R)
    (hrec : SignSound z (recover ()) := by trivial) :
    z ≠ 0 ∧ (∀ i, Contains decode (R.dw i) (e * v * mask z * x i)) ∧
      Contains decode R.db (e * v * mask z) ∧
      Contains decode R.dv (e * ReluNetworkInference.relu z) := by
  have hsign := resolve_sound hl hz hp (recover := recover) hrec
  simp only [backwardRow, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  · rename_i hpos
    rw [hpos] at hsign
    have pos : 0 < z := hsign
    split at hr <;> try contradiction
    rename_i db hdb
    split at hr <;> try contradiction
    rename_i dw hdw
    split at hr <;> try contradiction
    rename_i dv hdv
    cases Option.some.inj hr
    simp only [mask, if_pos pos, mul_one, ReluNetworkInference.relu, max_eq_right pos.le]
    have hb := hm _ _ _ _ _ hdb he hv
    exact ⟨pos.ne', fun i => hm _ _ _ _ _ (DirectedRelu.collect_sound hdw i) hb (hx i),
      hb, hm _ _ _ _ _ hdv he hp⟩
  · rename_i hneg
    rw [hneg] at hsign
    have neg : z < 0 := hsign
    cases Option.some.inj hr
    have h0 : Contains decode ⟨zero, zero⟩ 0 := ⟨0, 0, hz, hz, le_rfl, le_rfl⟩
    simp only [mask, if_neg (not_lt_of_ge neg.le), mul_zero, zero_mul,
      ReluNetworkInference.relu, max_eq_left neg.le]
    exact ⟨neg.ne, fun _ => h0, h0, h0⟩

/-- Retain the strict signs needed when this pass is used as a suffix. -/
theorem run_certifies (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hs : OpSound decode sub (· - ·)) (hmax : HardwareMultiplication.SelectSound decode mx max)
    (hl : HardwareDivision.CompareSound decode lt) (hz : decode zero = some 0)
    {W : Fin h → Fin n → Bounds F} {B V : Fin h → Bounds F}
    {C T D : Bounds F} {X : Fin n → Bounds F} {R : Fin h → Row F n}
    (p : Params n h) (x : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j i, Contains decode (W j i) (p.1 j i))
    (hb : ∀ j, Contains decode (B j) (p.2.1 j))
    (hv : ∀ j, Contains decode (V j) (p.2.2.1 j))
    (hc : Contains decode C p.2.2.2) (hx : ∀ i, Contains decode (X i) (x i))
    (ht : Contains decode T t)
    {recover : Fin h → Option Bool}
    (hr : run (m := Id) add mul sub mx lt zero W B V C X T recover = some (R, D))
    (hrec : ∀ j, SignSound (preactivation p x j) (recover j) := by intro; trivial) :
    let g := gradient p x t
    (∀ j, preactivation p x j ≠ 0) ∧
      (∀ j i, Contains decode ((R j).dw i) (g.1 j i)) ∧
      (∀ j, Contains decode (R j).db (g.2.1 j)) ∧
      (∀ j, Contains decode (R j).dv (g.2.2.1 j)) ∧ Contains decode D g.2.2.2 := by
  simp only [run, Bind.bind, Pure.pure] at hr
  split at hr <;> try contradiction
  rename_i P O hf
  obtain ⟨hp, ho⟩ := DirectedRelu.forward_encloses ha hm hmax hz
    p.1 p.2.1 p.2.2.1 p.2.2.2 x hw hb hv hc hx hf
  split at hr <;> try contradiction
  rename_i E he
  have herr := hs _ _ _ _ _ he ho ht
  split at hr <;> try contradiction
  rename_i rows hrw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  have hrow := fun j => row_encloses hm hl hz hx herr (hv j) (hp j)
    (DirectedRelu.collect_sound hrw j) (hrec j)
  exact ⟨fun j => (hrow j).1, fun j => (hrow j).2.1,
    fun j => (hrow j).2.2.1, fun j => (hrow j).2.2.2, herr⟩

/-- Success both discharges the exact differentiability hypothesis and
encloses every coefficient of the total derivative for each admitted input. -/
theorem run_encloses (ha : OpSound decode add (· + ·)) (hm : OpSound decode mul (· * ·))
    (hs : OpSound decode sub (· - ·)) (hmax : HardwareMultiplication.SelectSound decode mx max)
    (hl : HardwareDivision.CompareSound decode lt) (hz : decode zero = some 0)
    {W : Fin h → Fin n → Bounds F} {B V : Fin h → Bounds F}
    {C T D : Bounds F} {X : Fin n → Bounds F} {R : Fin h → Row F n}
    (p : Params n h) (x : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j i, Contains decode (W j i) (p.1 j i))
    (hb : ∀ j, Contains decode (B j) (p.2.1 j))
    (hv : ∀ j, Contains decode (V j) (p.2.2.1 j))
    (hc : Contains decode C p.2.2.2) (hx : ∀ i, Contains decode (X i) (x i))
    (ht : Contains decode T t)
    {recover : Fin h → Option Bool}
    (hr : run (m := Id) add mul sub mx lt zero W B V C X T recover = some (R, D))
    (hrec : ∀ j, SignSound (preactivation p x j) (recover j) := by intro; trivial) :
    let g := gradient p x t
    HasFDerivAt (loss x t) (pairing g) p ∧
      (∀ j i, Contains decode ((R j).dw i) (g.1 j i)) ∧
      (∀ j, Contains decode (R j).db (g.2.1 j)) ∧
      (∀ j, Contains decode (R j).dv (g.2.2.1 j)) ∧ Contains decode D g.2.2.2 := by
  obtain ⟨hne, hg⟩ := run_certifies ha hm hs hmax hl hz p x t hw hb hv hc hx ht hr hrec
  exact ⟨hasFDerivAt_loss p x t hne, hg⟩

end GeneralizedIntervalArithmetic.DirectedBackprop
