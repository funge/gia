import GradientQuadraticProgram

namespace GeneralizedIntervalArithmetic.GradientLowRank
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientJoint GradientLine
open GradientQuadratic (Divide hull)
open DirectedReluProgram (collect)

variable {F : Type} {n h k : Nat} {m : Type → Type} [Monad m] (e : Engine F m)
    (divide : Divide F m)

/-- Form the support functional A - r B before taking ranges. -/
@[nospecialize]
def residual (r : Bounds F) (A B : Form F n) : m (Option (Form F n)) := do
  let sub := fun a b => do
    let some p ← e.mul r b | return none
    e.sub a p
  let some w ← collect (fun j => sub (A.coeff j) (B.coeff j)) | return none
  let some c ← sub A.offset B.offset | return none
  return some ⟨w,c⟩

/-- Only strict signs fix coordinates. Parallel or unresolved generators
stay on the face, including the pivot itself. -/
def pin (upper : Bool) (X W : Bounds F) : Bounds F :=
  if e.lt e.zero W.lo then point (if upper then X.hi else X.lo)
  else if e.lt W.hi e.zero then point (if upper then X.lo else X.hi)
  else X

/-- On this support face the product is (D + r t)t, with t = B(x).
Reuse the quadratic client in one dimension, even for tied slopes. -/
@[nospecialize]
def project (X : Box F n) (B D : Form F n) (r : Bounds F) (upper : Bool) :
    m (Option (Bounds F)) := do
  let Y := fun j => pin e upper (X j) (D.coeff j)
  let some T ← range e Y B | return none
  let some C ← range e Y D | return none
  GradientQuadratic.enclose (n := 1) e divide (fun _ => T)
    ⟨fun _ => r,C⟩ (input e 0)

@[nospecialize]
def pivot (X : Box F n) (A B : Form F n) (i : Fin n) : m (Option (Bounds F)) := do
  unless HardwareDivision.awayZero e.lt e.zero (B.coeff i) do return none
  let some r ← divide (A.coeff i) (B.coeff i) | return none
  let some D ← residual e r A B | return none
  let some L ← project e divide X B D r false | return none
  let some H ← project e divide X B D r true | return none
  return some (hull e L H)

/-- All candidate directions must succeed. Discarding even one could
remove part of the boundary. -/
@[nospecialize]
def sweep (f : Fin n → m (Option (Bounds F))) (i : Fin n) :
    List (Fin n) → m (Option (Bounds F))
  | [] => f i
  | j :: rest => do
    let some P ← f i | return none
    let some Q ← sweep f j rest | return none
    return some (hull e P Q)

def enclose (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) :=
  match (List.finRange n).filter (fun i => !zeroBound e (B.coeff i)) with
  | [] => pure none
  | i :: rest => sweep e (pivot e divide X A B) i rest

@[nospecialize]
def tighten (X : Box F n) (P : Bounds F) (f : Entry F n) : m (Option (Bounds F)) := do
  let some B := f.2 | return some P
  unless e.lt P.lo P.hi do return some P
  return some (retain e P (← enclose e divide X f.1 B))

/-- Reuse both the joint coefficient table and the quadratic enclosure. -/
abbrev evaluate (pick : Box F n → Option (Fin n))
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) :=
  evaluateWith e (fun X P G => do
    let Q ← mapEntries P (fun q => GradientQuadratic.tighten e divide X (P q) (G q))
    if ((List.finRange n).filter (fun i => e.lt (X i).lo (X i).hi)).length < 2 then return Q
    mapEntries Q (fun q => tighten e divide X (Q q) (G q)))
    pick W b U d v c T

end GeneralizedIntervalArithmetic.GradientLowRank
