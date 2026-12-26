import GradientJointProgram

namespace GeneralizedIntervalArithmetic.GradientQuadratic
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientJoint GradientLine
open DirectedReluProgram (collect)

abbrev Divide (F : Type) (m : Type → Type) := Bounds F → Bounds F → m (Option (Bounds F))

variable {F : Type} {n h k : Nat} {m : Type → Type} [Monad m] (e : Engine F m)
    (divide : Divide F m)

def hull (P Q : Bounds F) : Bounds F := HardwareAffine.hull e.mn e.mx ⟨P,Q⟩

/-- Endpoints of (a + u t)(b + v t) use the same input word. -/
@[nospecialize]
def endpoint (a b u v : Bounds F) (t : F) : m (Option (Bounds F)) := do
  let some p ← e.mul u (point t) | return none
  let some q ← e.mul v (point t) | return none
  let some l ← e.add a p | return none
  let some r ← e.add b q | return none
  e.mul l r

/-- Include the unconstrained vertex value. Its input need never be
representable. A zero-inclusive uncertain curvature cannot justify division. -/
@[nospecialize]
def parabola (a b u v T : Bounds F) : m (Option (Bounds F)) := do
  let some L ← endpoint e a b u v T.lo | return none
  let some R ← endpoint e a b u v T.hi | return none
  let some C ← e.mul u v | return none
  if zeroBound e C then return some (hull e L R)
  unless HardwareDivision.awayZero e.lt e.zero C do return none
  let some p ← e.mul u b | return none
  let some q ← e.mul v a | return none
  let some D ← e.sub p q | return none
  let some H ← e.mul e.half D | return none
  let some S ← e.mul H H | return none
  let some N ← e.sub (point e.zero) ⟨e.mx e.zero S.lo,S.hi⟩ | return none
  let some V ← divide N C | return none
  return some (hull e (hull e L R) V)

/-- Leave one varying coordinate symbolic. All other coordinates contribute
to the two intercepts. Prefer an axis shared by both factors. -/
@[nospecialize]
def slice (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) := do
  let axes := (List.finRange n).filter (fun i => e.lt (X i).lo (X i).hi)
  let shared := axes.find? (fun i => !zeroBound e (A.coeff i) && !zeroBound e (B.coeff i))
  let some i := shared.orElse fun _ => axes.head? | return none
  let Y := fun j => if j = i then point e.zero else X j
  let some a ← range e Y A | return none
  let some b ← range e Y B | return none
  parabola e divide a b (A.coeff i) (B.coeff i) (X i)

inductive Direction where
  | increasing | decreasing | free
  deriving BEq

/-- The partial derivative interval also bounds the mixed differences
between two inputs, since a and b are valid over the entire original box. -/
@[nospecialize]
def direction (a b u v : Bounds F) : m (Option Direction) := do
  let some p ← e.mul u b | return none
  let some q ← e.mul v a | return none
  let some D ← e.add p q | return none
  if !e.lt D.lo e.zero then return some .increasing
  if !e.lt e.zero D.hi then return some .decreasing
  return some .free

def faces (X : Bounds F) : Direction → Bounds F × Bounds F
  | .increasing => (point X.lo,point X.hi)
  | .decreasing => (point X.hi,point X.lo)
  | .free => (X,X)

@[nospecialize]
def faceBound (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) := do
  let some a ← range e X A | return none
  let some b ← range e X B | return none
  let some P ← e.mul a b | return none
  return some (retain e P (← slice e divide X A B))

/-- Pin all certified monotone directions simultaneously. If every
direction is free, solve the same slice just once. -/
@[nospecialize]
def enclose (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) := do
  let some a ← range e X A | return none
  let some b ← range e X B | return none
  let some D ← collect (fun i => direction e a b (A.coeff i) (B.coeff i)) | return none
  if (List.finRange n).all (fun i => D i == .free) then return ← slice e divide X A B
  let some L ← faceBound e divide (fun i => (faces (X i) (D i)).1) A B | return none
  let some R ← faceBound e divide (fun i => (faces (X i) (D i)).2) A B | return none
  return some ⟨L.lo,R.hi⟩

/-- Biases and collapsed results need no product analysis. A failed
optional bound leaves this coefficient's joint result intact. -/
@[nospecialize]
def tighten (X : Box F n) (P : Bounds F) (f : Entry F n) : m (Option (Bounds F)) := do
  let some B := f.2 | return some P
  unless e.lt P.lo P.hi do return some P
  return some (retain e P (← enclose e divide X f.1 B))

abbrev evaluate (pick : Box F n → Option (Fin n))
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) :=
  evaluateWith e (fun X P G => mapEntries P (fun q => tighten e divide X (P q) (G q)))
    pick W b U d v c T

end GeneralizedIntervalArithmetic.GradientQuadratic
