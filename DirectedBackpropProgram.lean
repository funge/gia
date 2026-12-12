import DirectedReluProgram

namespace GeneralizedIntervalArithmetic.DirectedBackpropProgram
open HardwareAddition DirectedReluProgram

/-- One row of dW and the corresponding entries of db and dv. -/
structure Row (F : Type) (n : Nat) where
  dw : Fin n → Bounds F
  db : Bounds F
  dv : Bounds F

variable {F : Type} {m : Type → Type} [Monad m] {n h : Nat}

/-- Consult the additional sign certificate only when neither endpoint
settles the sign. Keep the callback lazy even in the compiled program. -/
def resolve (lt : F → F → Bool) (zero : F) (P : Bounds F)
    (recover : Unit → Option Bool) : Option Bool :=
  if lt zero P.lo then some true
  else if lt P.hi zero then some false
  else recover ()

/-- Decide the mask before computing any products. An active row may use P
itself for dv since its exact activation equals its preactivation. -/
@[nospecialize]
def backwardRow (mul : Bounds F → Bounds F → m (Option (Bounds F)))
    (lt : F → F → Bool) (zero : F) (X : Fin n → Bounds F)
    (E V P : Bounds F) (recover : Unit → Option Bool := fun _ => none) :
    m (Option (Row F n)) := do
  match resolve lt zero P recover with
  | some true =>
    let some db ← mul E V | return none
    let some dw ← collect (fun i => mul db (X i)) | return none
    let some dv ← mul E P | return none
    return some ⟨dw, db, dv⟩
  | some false =>
    let z : Bounds F := ⟨zero, zero⟩
    return some ⟨fun _ => z, z, z⟩
  | none => return none

/-- The prediction error also supplies dc. A failure anywhere returns unknown.
Without a fallback the original strict directed guard applies. -/
@[nospecialize]
def run (add mul sub : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (lt : F → F → Bool) (zero : F)
    (W : Fin h → Fin n → Bounds F) (B V : Fin h → Bounds F)
    (C : Bounds F) (X : Fin n → Bounds F) (T : Bounds F)
    (recover : Fin h → Option Bool := fun _ => none) :
    m (Option ((Fin h → Row F n) × Bounds F)) := do
  let some (P, O) ← forward add mul mx zero W B V C X | return none
  let some E ← sub O T | return none
  let some R ← collect (fun j =>
    backwardRow mul lt zero X E (V j) (P j) (fun _ => recover j)) | return none
  return some (R, E)

end GeneralizedIntervalArithmetic.DirectedBackpropProgram
