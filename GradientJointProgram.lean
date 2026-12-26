import GradientAffineProgram

namespace GeneralizedIntervalArithmetic.GradientJoint
open HardwareAddition DirectedTwoHiddenProgram DirectedGradient GradientBox GradientLine
open DirectedReluProgram (collect)

variable {F : Type} {n h k : Nat} {m : Type → Type} [Monad m] (e : Engine F m)

/-- Interval coefficients in the original input basis. No normalization
by a box width, even for collapsed or subnormal coordinates. -/
structure Form (F : Type) (n : Nat) where
  coeff : Fin n → Bounds F
  offset : Bounds F

@[inline]
def zero : Form F n := ⟨fun _ => point e.zero,point e.zero⟩

@[inline]
def input (i : Fin n) : Form F n :=
  ⟨fun j => point (if j = i then e.one else e.zero),point e.zero⟩

@[nospecialize]
def linear (W : Fin h → F) (b : F) (A : Fin h → Form F n) : m (Option (Form F n)) := do
  let w := fun j => point (W j)
  let some a ← collect (fun i => DirectedDotProductProgram.run e.add e.mul e.zero w
      (fun j => (A j).coeff i)) | return none
  let some c ← DirectedReluProgram.affine e.add e.mul e.zero w
      (fun j => (A j).offset) (point b) | return none
  return some ⟨a,c⟩

@[nospecialize]
def scale (v : F) (A : Form F n) : m (Option (Form F n)) := do
  let some a ← collect (fun i => e.mul (point v) (A.coeff i)) | return none
  let some c ← e.mul (point v) A.offset | return none
  return some ⟨a,c⟩

@[nospecialize]
def range (X : Box F n) (A : Form F n) : m (Option (Bounds F)) :=
  DirectedReluProgram.affine e.add e.mul e.zero A.coeff X A.offset

/-- Combine coefficients before evaluating either square, so terms
depending on the same input can cancel in every dimension. -/
@[nospecialize]
def square (op : Bounds F → Bounds F → m (Option (Bounds F)))
    (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) := do
  let some a ← collect (fun i => op (A.coeff i) (B.coeff i)) | return none
  let some c ← op A.offset B.offset | return none
  let some R ← range e X ⟨a,c⟩ | return none
  let some H ← e.mul e.half R | return none
  let some P ← e.mul H H | return none
  return some ⟨e.mx e.zero P.lo,P.hi⟩

@[nospecialize]
def polar (X : Box F n) (A B : Form F n) : m (Option (Bounds F)) := do
  let some P ← square e e.add X A B | return none
  let some Q ← square e e.sub X A B | return none
  e.sub P Q

/-- A missing second factor denotes a bias. Keep the independent product
if the difference of squares overflows, and conversely. -/
abbrev Entry (F : Type) (n : Nat) := Form F n × Option (Form F n)

def retain (P : Bounds F) : Option (Bounds F) → Bounds F
  | some R => intersect e P R
  | none => P

@[nospecialize]
def tighten (X : Box F n) (P : Bounds F) (f : Entry F n) : m (Option (Bounds F)) := do
  let some a ← range e X f.1 | return some P
  let some B := f.2 | return some (intersect e P a)
  if zeroBound e a then return some (intersect e P (point e.zero))
  let some b ← range e X B | return some P
  if zeroBound e b then return some (intersect e P (point e.zero))
  let R := retain e P (← e.mul a b)
  return some (retain e R (← polar e X f.1 B))

/-- Use the box sign checks for both layers. Carry the first layer's
activation bounds separately for the second sign check. -/
@[nospecialize]
def first (W : Fin n → F) (b : F) (X : Box F n) :
    m (Option (Bool × Bounds F × Form F n)) := do
  let some (g,R) ← prepare e.add e.mul e.mx e.lt e.zero e.cert W b X | return none
  return some (g,R,if g then ⟨fun i => point (W i),point b⟩ else zero e)

@[nospecialize]
def second (U : Fin h → F) (d : F) (A : Fin h → Bool × Bounds F × Form F n) :
    m (Option (Bool × Form F n)) := do
  let some (g,_) ← prepare e.add e.mul e.mx e.lt e.zero e.cert U d (fun j => (A j).2.1)
    | return none
  if !g then return some (false,zero e)
  let some B ← linear e U d (fun j => (A j).2.2) | return none
  return some (true,B)

@[nospecialize]
def entries (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) (X : Box F n) :
    m (Option (Coord n h k → Entry F n)) := do
  let some A ← collect (fun j => first e (W j) (b j) X) | return none
  let some B ← collect (fun l => second e (U l) (d l) A) | return none
  let some Y ← linear e v c (fun l => (B l).2) | return none
  let some o ← e.sub Y.offset (point T) | return none
  let E := { Y with offset := o }
  let some D ← collect (fun l => if (B l).1 then scale e (v l) E else pure (some (zero e)))
    | return none
  let some H ← collect (fun j => if (A j).1 then linear e (fun l => U l j) e.zero D
      else pure (some (zero e))) | return none
  return some fun
    | .weight₁ j i => (H j,some (input e i))
    | .bias₁ j => (H j,none)
    | .weight₂ l j => (D l,some (A j).2.2)
    | .bias₂ l => (D l,none)
    | .output l => (E,some (B l).2)
    | .bias => (E,none)

@[nospecialize]
def mapEntries (P : Coord n h k → Bounds F) (step : Coord n h k → m (Option (Bounds F))) :
    m (Coord n h k → Bounds F) := do
  let some W ← collect (fun j => collect (fun i => step (.weight₁ j i))) | return P
  let some b ← collect (fun j => step (.bias₁ j)) | return P
  let some U ← collect (fun l => collect (fun j => step (.weight₂ l j))) | return P
  let some d ← collect (fun l => step (.bias₂ l)) | return P
  let some v ← collect (fun l => step (.output l)) | return P
  let some c ← step .bias | return P
  return fun
    | .weight₁ j i => W j i
    | .bias₁ j => b j
    | .weight₂ l j => U l j
    | .bias₂ l => d l
    | .output l => v l
    | .bias => c

def improve (X : Box F n) (P : Coord n h k → Bounds F) (G : Coord n h k → Entry F n) :
    m (Coord n h k → Bounds F) :=
  mapEntries P (fun q => tighten e X (P q) (G q))

/-- Singleton samples need no additional dependence analysis. -/
@[nospecialize]
def evaluateWith
    (post : Box F n → (Coord n h k → Bounds F) → (Coord n h k → Entry F n) →
      m (Coord n h k → Bounds F))
    (pick : Box F n → Option (Fin n))
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) (X : Box F n) :
    m (Option (Coord n h k → Bounds F)) := do
  let some P ← GradientAffine.evaluate e pick W b U d v c T X | return none
  unless (List.finRange n).any (fun i => e.lt (X i).lo (X i).hi) do return some P
  let some G ← entries e W b U d v c T X | return some P
  return some (← post X (← improve e X P G) G)

abbrev evaluate (pick : Box F n → Option (Fin n))
    (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c T : F) :=
  evaluateWith e (fun _ P _ => pure P) pick W b U d v c T

end GeneralizedIntervalArithmetic.GradientJoint
