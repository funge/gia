import ExactSignProgram

namespace GeneralizedIntervalArithmetic.DirectedTwoHiddenProgram
open HardwareAddition DirectedReluProgram DirectedBackpropProgram

abbrev Certificate (F : Type) :=
  {d : Nat} → (Fin d → F) → F → (Fin d → Bounds F) → Option Bool

variable {F : Type} {m : Type → Type} [Monad m] {n h k : Nat}

def binary64 (bits : F → Binary64.Word) : Certificate F :=
  fun W b X => ExactSignProgram.certify (fun i => bits (W i)) (bits b)
    (fun i => ⟨bits (X i).lo, bits (X i).hi⟩)

def point (a : F) : Bounds F := ⟨a, a⟩

/-- Keep the certified mask with the activation. A recovered inactive row
contributes exactly zero even when its directed upper endpoint is positive. -/
@[nospecialize]
def prepare (add mul : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (lt : F → F → Bool) (zero : F) (cert : Certificate F)
    (W : Fin n → F) (b : F) (X : Fin n → Bounds F) : m (Option (Bool × Bounds F)) := do
  let some P ← affine add mul zero (fun i => point (W i)) X (point b) | return none
  let some active := resolve lt zero P (fun _ => cert W b X) | return none
  return some (active, if active then ⟨mx zero P.lo, mx zero P.hi⟩ else point zero)

structure FirstRow (F : Type) (n : Nat) where
  dw : Fin n → Bounds F
  db : Bounds F

/-- Test the first mask before the whole transpose dot product. -/
@[nospecialize]
def backward (add mul : Bounds F → Bounds F → m (Option (Bounds F))) (zero : F)
    (X : Fin n → Bounds F) (active : Bool) (D : Fin k → Bounds F) (col : Fin k → F) :
    m (Option (FirstRow F n)) := do
  if !active then return some ⟨fun _ => point zero, point zero⟩
  let some db ← DirectedDotProductProgram.run add mul zero D (fun l => point (col l))
    | return none
  let some dw ← collect (fun i => mul db (X i)) | return none
  return some ⟨dw, db⟩

abbrev Grad (F : Type) (n h k : Nat) :=
  (Fin h → FirstRow F n) × (Fin k → Row F h) × Bounds F

/-- The second layer sees the Cartesian box of the first activations. -/
@[nospecialize]
def run (add mul sub : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (lt : F → F → Bool) (zero : F) (cert : Certificate F)
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c : F) (X : Fin n → Bounds F) (t : F) :
    m (Option (Grad F n h k)) := do
  let some A ← collect (fun j => prepare add mul mx lt zero cert (W j) (b j) X)
    | return none
  let H := fun j => (A j).2
  let some (R, E) ← DirectedBackpropProgram.run add mul sub mx lt zero
      (fun l j => point (U l j)) (fun l => point (d l)) (fun l => point (v l))
      (point c) H (point t) (fun l => cert (U l) (d l) H) | return none
  let some L ← collect (fun j => backward add mul zero X (A j).1
      (fun l => (R l).db) (fun l => U l j)) | return none
  return some (L, R, E)

end GeneralizedIntervalArithmetic.DirectedTwoHiddenProgram
