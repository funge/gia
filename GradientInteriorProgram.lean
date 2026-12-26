import GradientBoxProgram

namespace GeneralizedIntervalArithmetic.GradientInterior
open GradientBox GradientLine HardwareAddition

/- The selector is an optimization only. It proposes input words, never
gradient values. All evidence is produced by GradientBox.probe. -/

variable {F : Type} {n h k : Nat}

/-- Fixed-point conversion in the selector's inner loop. Shift the
significand directly to avoid recomputing large powers on every lookup. -/
def shiftedUnits (w : Binary64.Word) : Option Int :=
  if w ≥ 2^64 ∨ Binary64.exponent w = 2047 then none
  else
    let k : Int := ↑(Binary64Format.significand w <<< (Binary64.exponent w - 1))
    some (if w < 2^63 then k else -k)

/-- Round a signed ratio in minimum-subnormal units to a binary64 word.
The step is one unit through the first normal binade. Carry into the
next binade is automatic, including at the subnormal boundary. -/
def nearestWord (num den : Int) : Option Binary64.Word := do
  guard (0 < den)
  let a := num.natAbs
  let b := den.natAbs
  let shift := (a / b).log2 - 52
  let divisor := b <<< shift
  let q := a / divisor
  let twice := 2 * (a % divisor)
  let up := divisor < twice || (twice == divisor && q % 2 == 1)
  let raw := (shift <<< 52) + q + (if up then 1 else 0)
  guard (raw < 2047 * 2^52)
  return (if num < 0 then 2^63 else 0) + raw

/-- Along one directed edge, store the value at t=0 and the change
between t=0 and t=1. Integer units are scaled once per network layer. -/
structure Form where
  start : Int
  delta : Int

def Form.scale (w : Int) (a : Form) : Form := ⟨w*a.start,w*a.delta⟩

private def affine (W : Fin n → Int) (b : Int) (x : Vector Form n) : Form :=
  (List.finRange n).foldl (fun a i =>
    let w := W i
    ⟨a.start + w*x[i].start, a.delta + w*x[i].delta⟩) ⟨b,0⟩

private def relu (a : Form) : Form :=
  if 0 < a.start then a else ⟨0,0⟩

structure Model (n h k : Nat) where
  W : Fin h → Fin n → Int
  b : Fin h → Int
  U : Fin k → Fin h → Int
  d : Fin k → Int
  v : Fin k → Int
  offset : Int

/-- For S units per one, the residual has scale S⁴. Each nonconstant
second factor has scale S³. Bias gradients have no interior vertex.
The activation pattern here is used only for guessing a location. -/
private def forms (S : Int) (m : Model n h k) (x : Vector Form n) :
    Form × (Coord n h k → Form) :=
  let a := Vector.ofFn fun j : Fin h => relu (affine (m.W j) (S*m.b j) x)
  let z := Vector.ofFn fun l : Fin k => relu (affine (m.U l) (S^2*m.d l) a)
  let e := affine m.v (S^3*m.offset) z
  let v := Vector.ofFn fun l : Fin k => if 0 < z[l].start then m.v l else 0
  let u := Vector.ofFn fun j : Fin h =>
    if 0 < a[j].start then
      (List.finRange k).foldl (fun r l => r + v[l] * m.U l j) (0 : Int)
    else 0
  (e, fun
    | .weight₁ j i => x[i].scale u[j]
    | .weight₂ l j => a[j].scale v[l]
    | .output l => z[l]
    | _ => ⟨0,0⟩)

/-- Reuse the fixed-point pass with a common lower corner and a single
varying input. The changes are coefficients in normalized box coordinates. -/
def onAxis (S : Int) (m : Model n h k) (units : F → Int) (X : Box F n) (i : Fin n) :
    Form × (Coord n h k → Form) :=
  forms S m (Vector.ofFn fun r =>
    let l := units (X r).lo
    ⟨l,if i = r then units (X r).hi - l else 0⟩)

/-- A useful vertex can close the one remaining gap. The threshold has
the same scale as the product. For C + Bt + At² the stationary value
is C + Bt/2. Compare by cross multiplication before rounding the input. -/
def vertex (a b : Form) (lower : Bool) (threshold : Int) : Option (Int × Int) :=
  let A := a.delta * b.delta
  let B := a.start * b.delta + b.start * a.delta
  let num := if lower then -B else B
  let den := if lower then 2*A else -2*A
  let diff := 2*den*(a.start*b.start - threshold) + B*num
  if 0 < num ∧ num < den ∧ (if lower then 0 < A ∧ diff ≤ 0 else A < 0 ∧ 0 ≤ diff)
  then some (num,den) else none

def axis? (units : F → Int) (hint : Vector Influence n) (X : Box F n) :
    Option (Fin n) := Id.run do
  let mut best := none
  let mut score := 0
  for i in List.finRange n do
    let d := (units (X i).hi - units (X i).lo).toNat * hint[i].slope.natAbs
    if score < d then
      best := some i
      score := d
  return best

private def gap (units : F → Int) (tol : Int) (c : Cell F) : Option (Bool × Int) :=
  let l := units c.box.lo + tol
  let u := units c.box.hi - tol
  let low := l < units c.evidence.minUpper
  let high := units c.evidence.maxLower < u
  if low ∧ ¬high then some (true,l)
  else if high ∧ ¬low then some (false,u)
  else none

/-- Exclude bias coordinates and first-layer weights with constant input
on this edge. Only unresolved products need the integer vertex estimate. -/
private def targets (units : F → Int) (tol : Int) (axis : Fin n)
    (G : Table F (Coord n h k)) : List (Coord n h k × Bool × Int) :=
  let qs : List (Coord n h k) := (List.finRange h).map (.weight₁ · axis) ++
    (List.finRange k).flatMap fun l =>
      (List.finRange h).map (.weight₂ l ·) ++ [.output l]
  qs.filterMap fun q => (gap units tol (G q)).map fun g => (q,g)

private def onEdge (S : Int) (m : Model n h k) (units : F → Int)
    (word : Binary64.Word → F) (X : Box F n) (axis : Fin n)
    (qs : List (Coord n h k × Bool × Int)) (side : Fin n → Bool) :
    Option (Trial F n) := Id.run do
  let l := units (X axis).lo
  let w := units (X axis).hi - l
  let x := Vector.ofFn fun i : Fin n =>
    if i = axis then (⟨l,w⟩ : Form)
    else ⟨units (if side i then (X i).hi else (X i).lo),0⟩
  let (a,f) := forms S m x
  for (q,lower,t) in qs do
    let some (num,den) := vertex a (f q) lower (t * S^6) | continue
    let some raw := nearestWord (l*den + w*num) den | continue
    let v := word raw
    if l < units v && units v < l+w then return some (.edge side axis v)
  return none

/-- Try at most one point per edge incident to the two signed corners
along the axis with greatest predicted residual variation. The directed
evaluator independently checks finiteness and strict membership. -/
def suggest (m : Model n h k) (units : F → Int) (word : Binary64.Word → F)
    (hint : Vector Influence n) (tol : F) : Suggest F (Coord n h k) n := fun X G => Id.run do
  let some axis := axis? units hint X | return []
  let qs := targets units (units tol) axis G
  if qs.isEmpty then return []
  let side := fun i : Fin n => decide (0 < hint[i].slope)
  let distinct := (List.finRange n).any fun i =>
    i != axis && units (X i).lo != units (X i).hi
  let sides := if distinct then [side,fun i => !(side i)] else [side]
  return sides.filterMap (onEdge (2^1074) m units word X axis qs)

end GeneralizedIntervalArithmetic.GradientInterior
