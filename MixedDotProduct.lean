import MixedDotProductProgram
import DirectedDotProduct
import BinaryFormatReuse

namespace GeneralizedIntervalArithmetic.MixedDotProduct
open HardwareAddition HardwareIntervalOps

/-- Explicit observed exact-product contract, not a machine axiom. In particular,
the input decoder and the accumulator decoder need not describe the same format. -/
def ProductExact {H F : Type} (input : H → Option ℝ) (output : F → Option ℝ)
    (product : H → H → Option F) : Prop :=
  ∀ a b x y, input a = some x → input b = some y →
    ∀ p, product a b = some p → output p = some (x*y)

/-- Heterogeneous inputs reuse the ordered traversal. Failure has no success claim. -/
theorem loop_encloses {H F : Type} {input : H → Option ℝ} {output : F → Option ℝ}
    {product : H → H → Option (Bounds F)}
    {add : Bounds F → Bounds F → Option (Bounds F)}
    (hp : ∀ a b x y O, input a = some x → input b = some y →
      product a b = some O → Contains output O (x*y))
    (ha : OpSound output add (· + ·))
    {n : ℕ} {I J : Fin n → H} {x y : Fin n → ℝ}
    {acc O : Bounds F} {a : ℝ} (hacc : Contains output acc a)
    (hx : ∀ i, input (I i) = some (x i)) (hy : ∀ i, input (J i) = some (y i))
    (hr : DirectedDotProductProgram.loop (m := Id) add product acc I J = some O) :
    Contains output O (a + IntervalDotProduct.dot x y) := by
  induction n generalizing acc O a with
  | zero =>
    have heq : acc = O := Option.some.inj hr
    subst O
    simpa [IntervalDotProduct.dot] using hacc
  | succ n ih =>
    simp only [DirectedDotProductProgram.loop] at hr
    cases hprod : product (I 0) (J 0) with
    | none => simp [hprod] at hr
    | some p =>
      cases hs : add acc p with
      | none => simp [hprod,hs] at hr
      | some s =>
        have ht : DirectedDotProductProgram.loop (m := Id) add product s
            (fun i : Fin n => I i.succ) (fun i => J i.succ) = some O := by
          simpa [hprod,hs] using hr
        have h := ih (ha _ _ _ _ _ hs hacc (hp _ _ _ _ _ (hx 0) (hy 0) hprod))
          (fun i => hx i.succ) (fun i => hy i.succ) ht
        simpa [IntervalDotProduct.dot,Fin.sum_univ_succ,add_assoc] using h

/-- Binary32 accumulation may round at every addition. The exact-product premise
and the existing directed addition contract suffice for enclosure, not exactness. -/
theorem run_encloses {H F : Type} {input : H → Option ℝ} {output : F → Option ℝ}
    {product : H → H → Option F} {add : Bounds F → Bounds F → Option (Bounds F)}
    (hp : ProductExact input output product) (ha : OpSound output add (· + ·))
    {zero : F} (hz : output zero = some 0)
    {n : ℕ} {I J : Fin n → H} {x y : Fin n → ℝ} {O : Bounds F}
    (hx : ∀ i, input (I i) = some (x i)) (hy : ∀ i, input (J i) = some (y i))
    (hr : MixedDotProductProgram.run (m := Id) product add zero I J = some O) :
    Contains output O (IntervalDotProduct.dot x y) := by
  have hprod : ∀ a b x y O, input a = some x → input b = some y →
      (match product a b with | some p => some (⟨p,p⟩ : Bounds F) | _ => none) = some O → Contains output O (x*y) := by
    intro a b x y O hx hy h
    cases he : product a b with
    | none => simp [he] at h
    | some p =>
      have ho : (⟨p,p⟩ : Bounds F) = O := by simpa [he] using h
      subst O
      exact ⟨x*y,x*y,hp _ _ _ _ hx hy _ he,hp _ _ _ _ hx hy _ he,le_rfl,le_rfl⟩
  have hzero : Contains output (⟨zero,zero⟩ : Bounds F) 0 := ⟨0,0,hz,hz,le_rfl,le_rfl⟩
  simp only [MixedDotProductProgram.run, DirectedDotProductProgram.run, Id.run, bind, pure] at hr
  have h := loop_encloses hprod ha hzero hx hy hr
  simpa using h

/-- The runtime's interval addition assembly reuses the existing paired-call
contract, with no exact-rounding or success premise. -/
theorem addBounds_sound {F : Type} {output : F → Option ℝ}
    {add : F → F → Option (F × F)}
    (ha : ∀ a b, CallSound output a b (add a b)) :
    OpSound output (MixedDotProductProgram.addBounds (m := Id) add) (· + ·) := by
  intro I J O x y hr hx hy
  cases h : add I.lo J.lo with
  | none => simp [MixedDotProductProgram.addBounds,h] at hr
  | some l =>
    have hr' : assemble (some l) (add I.hi J.hi) = some O := by
      simpa [MixedDotProductProgram.addBounds,h] using hr
    exact assemble_encloses (h ▸ ha I.lo J.lo) (ha I.hi J.hi) hr' hx hy

/-- Successful shared traversal from observed exact products and scalar directed
addition calls. Conformance of a particular binary32 backend remains a premise. -/
theorem paired_run_encloses {H F : Type} {input : H → Option ℝ} {output : F → Option ℝ}
    {product : H → H → Option F} {add : F → F → Option (F × F)}
    (hp : ProductExact input output product) (ha : ∀ a b, CallSound output a b (add a b))
    {zero : F} (hz : output zero = some 0)
    {n : ℕ} {I J : Fin n → H} {x y : Fin n → ℝ} {O : Bounds F}
    (hx : ∀ i, input (I i) = some (x i)) (hy : ∀ i, input (J i) = some (y i))
    (hr : MixedDotProductProgram.run (m := Id) product
      (MixedDotProductProgram.addBounds add) zero I J = some O) :
    Contains output O (IntervalDotProduct.dot x y) :=
  run_encloses hp (addBounds_sound ha) hz hx hy hr

/-- The input family discharges mathematical product representability; it does
not discharge the native codec or directed binary32 addition contracts. -/
theorem binary16_products {n : ℕ} {x y : Fin n → ℚ}
    (hx : ∀ i, FormatDigits.Repaired BinaryFormatReuse.binary16 (x i))
    (hy : ∀ i, FormatDigits.Repaired BinaryFormatReuse.binary16 (y i)) :
    ∀ i, FormatDigits.Repaired BinaryFormatReuse.binary32 (x i*y i) :=
  fun i => BinaryFormatReuse.binary16_product (hx i) (hy i)

end GeneralizedIntervalArithmetic.MixedDotProduct
