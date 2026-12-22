import Binary64Units
import DirectedBackpropProgram

namespace GeneralizedIntervalArithmetic.ExactSignProgram
open Binary64 HardwareAddition

/-- Exact affine bounds in units of 2⁻²¹⁴⁸. Products already use that
scale. Lift the bias from 2⁻¹⁰⁷⁴ units once. Reject malformed inputs. -/
def bounds : {n : Nat} → (Fin n → Word) → Word → (Fin n → Bounds Word) →
    Option (Bounds Int)
  | 0, _, b, _ => do
    let k ← units b
    let c := k * 2^1074
    return ⟨c, c⟩
  | n+1, W, b, X => do
    let w ← units (W 0)
    let l ← units (X 0).lo
    let u ← units (X 0).hi
    guard (l ≤ u)
    let rest ← bounds (fun i : Fin n => W i.succ) b (fun i => X i.succ)
    let a := w * l
    let d := w * u
    return ⟨min a d + rest.lo, max a d + rest.hi⟩

/-- One fixed row, over the entire original input box. -/
def certify {n : Nat} (W : Fin n → Word) (b : Word) (X : Fin n → Bounds Word) :
    Option Bool := do
  let z ← bounds W b X
  if 0 < z.lo then some true
  else if z.hi < 0 then some false
  else none

/-- Pass the same fixed weights, biases and box to both paths. Only the
ambiguous rows use the word decoder. -/
def run {F : Type} {m : Type → Type} [Monad m] {n h : Nat}
    (add mul sub : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (lt : F → F → Bool) (zero : F) (bits : F → Word)
    (W : Fin h → Fin n → F) (B V : Fin h → F)
    (C : F) (X : Fin n → Bounds F) (T : F) :
    m (Option ((Fin h → DirectedBackpropProgram.Row F n) × Bounds F)) :=
  let point := fun a => (⟨a, a⟩ : Bounds F)
  DirectedBackpropProgram.run add mul sub mx lt zero
    (fun j i => point (W j i)) (fun j => point (B j)) (fun j => point (V j))
    (point C) X (point T) (fun j =>
      certify (fun i => bits (W j i)) (bits (B j)) (fun i => ⟨bits (X i).lo, bits (X i).hi⟩))

end GeneralizedIntervalArithmetic.ExactSignProgram
