import DirectedReluProgram

namespace GeneralizedIntervalArithmetic.DirectedBackpropProgram
open HardwareAddition DirectedReluProgram

/-- One row of dW and the corresponding entries of db and dv. -/
structure Row (F : Type) (n : Nat) where
  dw : Fin n → Bounds F
  db : Bounds F
  dv : Bounds F

variable {F : Type} {m : Type → Type} [Monad m] {n h : Nat}

/-- Inspect the stored preactivation before doing any gradient arithmetic.
A zero-inclusive interval gives no mask. An inactive row needs no products. -/
def backwardRow (mul : Bounds F → Bounds F → m (Option (Bounds F)))
    (lt : F → F → Bool) (zero : F) (X : Fin n → Bounds F)
    (E V P : Bounds F) : m (Option (Row F n)) := do
  if lt zero P.lo then
    let some db ← mul E V | return none
    let some dw ← collect (fun i => mul db (X i)) | return none
    let some dv ← mul E P | return none
    return some ⟨dw, db, dv⟩
  else if lt P.hi zero then
    let z : Bounds F := ⟨zero, zero⟩
    return some ⟨fun _ => z, z, z⟩
  else
    return none

/-- The prediction error also supplies dc. A failure anywhere returns unknown. -/
def run (add mul sub : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (lt : F → F → Bool) (zero : F)
    (W : Fin h → Fin n → Bounds F) (B V : Fin h → Bounds F)
    (C : Bounds F) (X : Fin n → Bounds F) (T : Bounds F) :
    m (Option ((Fin h → Row F n) × Bounds F)) := do
  let some (P, O) ← forward add mul mx zero W B V C X | return none
  let some E ← sub O T | return none
  let some R ← collect (fun j => backwardRow mul lt zero X E (V j) (P j)) | return none
  return some (R, E)

end GeneralizedIntervalArithmetic.DirectedBackpropProgram
