import DirectedRefinementProgram
import DirectedTwoHiddenProgram
import GradientCoord

namespace GeneralizedIntervalArithmetic.DirectedGradient
open HardwareAddition DirectedTwoHiddenProgram DirectedRefinement GradientLine
open HardwareAffine (Form)
open DirectedReluProgram (collect)

structure Engine (F : Type) (m : Type → Type) extends Ops F m where
  zero : F
  one : F
  lt : F → F → Bool
  cert : Certificate F

variable {F : Type} {m : Type → Type} [Monad m] {n h k : Nat} (e : Engine F m)

def constant (x : F) : Form F := ⟨point x,point x⟩

/-- A shared mask is valid only if both endpoint signs are certified and agree. -/
@[nospecialize]
def row (W : Fin n → F) (b : F) (X : Fin n → Form F) :
    m (Option (Bool × Form F)) := do
  let some (p,A) ← prepare e.add e.mul e.mx e.lt e.zero e.cert W b (fun i => (X i).atZero)
    | return none
  let some (q,B) ← prepare e.add e.mul e.mx e.lt e.zero e.cert W b (fun i => (X i).atOne)
    | return none
  if p = q then return some (p,⟨A,B⟩) else return none

@[nospecialize]
def linear (W : Fin n → F) (b : F) (X : Fin n → Form F) : m (Option (Form F)) := do
  let eval := DirectedReluProgram.affine e.add e.mul e.zero (fun i => point (W i))
  let some A ← eval (fun i => (X i).atZero) (point b) | return none
  let some B ← eval (fun i => (X i).atOne) (point b) | return none
  return some ⟨A,B⟩

@[nospecialize]
def secondDelta (active : Bool) (v : F) (E : Form F) : m (Option (Form F)) :=
  if active then HardwareAffine.scale e.mul (point v) E else pure (some (constant e.zero))

@[nospecialize]
def firstDelta (active : Bool) (col : Fin k → F) (D : Fin k → Form F) :
    m (Option (Form F)) :=
  if active then linear e col e.zero D else pure (some (constant e.zero))

abbrev Factors (F : Type) (n h k : Nat) := Coord n h k → Form F × Form F

/-- Share endpoint propagation across every coordinate and refinement depth.
Inactive rows bypass the corresponding products and transpose sums. -/
@[nospecialize]
def factors (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c : F) (X : Fin n → Form F) (t : F) :
    m (Option (Factors F n h k)) := do
  let some A ← collect (fun j => row e (W j) (b j) X) | return none
  let some B ← collect (fun l => row e (U l) (d l) (fun j => (A j).2)) | return none
  let some Y ← linear e v c (fun l => (B l).2) | return none
  let some E ← HardwareAffine.combine e.sub Y (constant t) | return none
  let some D ← collect (fun l => secondDelta e (B l).1 (v l) E) | return none
  let some H ← collect (fun j => firstDelta e (A j).1 (fun l => U l j) D) | return none
  return some fun
    | .weight₁ j i => (H j, X i)
    | .bias₁ j => (H j, constant e.one)
    | .weight₂ l j => (D l, (A j).2)
    | .bias₂ l => (D l, constant e.one)
    | .output l => (E, (B l).2)
    | .bias => (E, constant e.one)

def zeroBound (a : Bounds F) : Bool := !e.lt a.lo e.zero && !e.lt e.zero a.hi

def zeroForm (I : Form F) : Bool := zeroBound e I.atZero && zeroBound e I.atOne

/-- In particular, skip the final gradient product and all curvature work
for inactive rows. A zero-inclusive bound alone does not trigger this path. -/
@[nospecialize]
def enclose (I J : Form F) (depth : Nat) : m (Option (Bounds F)) :=
  if zeroForm e I || zeroForm e J then pure (some (point e.zero))
  else refine e.toOps I J depth

end GeneralizedIntervalArithmetic.DirectedGradient
