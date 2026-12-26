import GradientBoxProgram

namespace GeneralizedIntervalArithmetic.GradientAffine
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientLine
open HardwareAffine (Form)
open DirectedReluProgram (collect)

variable {F : Type} {n h k : Nat} {m : Type → Type} [Monad m] (e : Engine F m)

/-- Sweep between two opposite faces. Every other coordinate keeps its
full interval on both faces, including when the selected axis collapses. -/
def faces (X : Box F n) (axis i : Fin n) : Form F :=
  if i = axis then ⟨point (X i).lo,point (X i).hi⟩ else ⟨X i,X i⟩

/-- A failed curvature operation only forfeits this coefficient's improvement. -/
@[nospecialize]
def tighten (P : Bounds F) (I J : Form F) : m (Option (Bounds F)) := do
  if zeroForm e I || zeroForm e J then return some P
  let some R ← HardwareAffine.product e.sub e.mul e.bubble I J | return some P
  return some (intersect e P (HardwareAffine.hull e.mn e.mx R))

/-- Share both face passes. Only products that can be quadratic along
the selected axis need the chord correction. -/
@[nospecialize]
def improve (axis : Fin n) (P : Coord n h k → Bounds F) (G : Factors F n h k) :
    m (Coord n h k → Bounds F) := do
  let step := fun q => tighten e (P q) (G q).1 (G q).2
  let some A ← collect (fun j => step (.weight₁ j axis)) | return P
  let some B ← collect (fun l => collect (fun j => step (.weight₂ l j))) | return P
  let some C ← collect (fun l => step (.output l)) | return P
  return fun q => match q with
    | .weight₁ j i => if i = axis then A j else P q
    | .weight₂ l j => B l j
    | .output l => C l
    | _ => P q

/-- The original pass remains the gate for derivative validity. Any
choice of axis is safe, including no axis for a singleton sample. -/
@[nospecialize]
def evaluate (pick : Box F n → Option (Fin n))
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c t : F) (X : Box F n) :
    m (Option (Coord n h k → Bounds F)) := do
  let some P ← GradientBox.evaluate e W b U d v c t X | return none
  let some axis := pick X | return some P
  let some G ← factors e W b U d v c (faces X axis) t | return some P
  return some (← improve e axis P G)

end GeneralizedIntervalArithmetic.GradientAffine
