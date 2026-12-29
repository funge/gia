import GradientOptimalProgram
import GradientLowRankProgram

namespace GeneralizedIntervalArithmetic.GradientRational
open HardwareAddition GradientBox GradientLine GradientInterior
open GradientWitness (Factor Segment segment)
open GradientOptimal (scale dot Lookup)
open DirectedReluProgram (collect)
open Binary64 (Word)

variable {F : Type} {n h k : Nat}

/-- Use the original inputs in minimum-subnormal units. The change vector
is the slope per unit, including for coordinates of zero width. -/
def constant (c : Int) : Factor n := ⟨c,Vector.replicate n 0⟩

def axis (i : Fin n) : Factor n :=
  ⟨0,Vector.ofFn fun j => if j = i then 1 else 0⟩

def times (w : Int) (a : Factor n) : Factor n :=
  ⟨w*a.base, Vector.ofFn fun i => w*a.change[i]⟩

def linear (w : Fin h → Int) (c : Int) (a : Fin h → Factor n) : Factor n :=
  ⟨dot w (fun j => (a j).base) + c,Vector.ofFn fun i => dot w (fun j => (a j).change[i])⟩

def atCorner (X : Box Int n) (a : Factor n) (high : Fin n → Bool) : Int :=
  dot (fun i => a.change[i]) (fun i => if high i then (X i).hi else (X i).lo) + a.base

def activate (X : Box Int n) (a : Factor n) : Option (Bool × Factor n) :=
  if 0 < atCorner X a (fun i => decide (a.change[i] < 0)) then some (true,a)
  else if atCorner X a (fun i => decide (0 < a.change[i])) < 0 then some (false,constant 0)
  else none

/-- Store the common residual and both delta vectors outside the
coordinate lookup. A leaf can reuse them for testing and solving. -/
@[inline]
def blockTable (m : Model n h k) (a : Fin h → Bool × Factor n) (b : Fin k → Bool × Factor n) :
    Lookup (Coord n h k) (Factor n × Factor n) :=
  let e := linear m.v (m.offset*scale^3) fun l => (b l).2
  let d := Vector.ofFn fun l => if (b l).1 then times (m.v l) e else constant 0
  let g := Vector.ofFn fun j => if (a j).1 then
    linear (fun l => m.U l j) 0 (fun l => d[l]) else constant 0
  ⟨fun
    | .weight₁ j i => (g[j],axis i)
    | .bias₁ j => (g[j],constant scale)
    | .weight₂ l j => (d[l],(a j).2)
    | .bias₂ l => (d[l],constant (scale^2))
    | .output l => (e,(b l).2)
    | .bias => (e,constant (scale^3))⟩

def blocks (m : Model n h k) (a : Fin h → Bool × Factor n) (b : Fin k → Bool × Factor n) :
    Coord n h k → Factor n × Factor n :=
  (blockTable m a b).get

/-- All six products have scale S⁷. Recheck strict signs over the full
box before using any of the resulting affine identities. -/
@[inline]
def factors {M : Type → Type} [Monad M] (m : Model n h k) (X : Box Int n) :
    M (Option (Coord n h k → Factor n × Factor n)) := do
  let some a ← collect (fun j => pure (activate X
    ⟨m.b j*scale,Vector.ofFn (m.W j)⟩)) | return none
  let some b ← collect (fun l => pure (activate X
    (linear (m.U l) (m.d l*scale^2) fun j => (a j).2))) | return none
  return some (blocks m a b)

structure Ratio where
  num : Int
  den : Int

/-- On the segment, use both ends and the stationary parameter if
strictly interior. Keep the denominator positive for either curvature. -/
def values (a b c d : Int) : List Ratio :=
  let u := c-a
  let v := d-b
  let p := -(a*v+b*u)
  let q := 2*(u*v)
  let r := if q < 0 then -p else p
  let s := if q < 0 then -q else q
  let ends : List Ratio := [⟨a*b,1⟩,⟨c*d,1⟩]
  if 0 < r ∧ r < s then ⟨(a*s+r*u)*(b*s+r*v),s*s⟩ :: ends else ends

def onSegment (X : Box Int n) (a b : Factor n) (s : Segment n) : List Ratio :=
  let l := fun i : Fin n => s.left[i]
  let r := fun i : Fin n => s.right[i]
  values (atCorner X a l) (atCorner X b l) (atCorner X a r) (atCorner X b r)

/-- Include the signed corners for a constant second factor. Otherwise
both signs of every nonzero pivot are needed, including tied slopes. -/
def sweep (X : Box Int n) (a b : Factor n) : List Ratio :=
  let axes := (List.finRange n).filter fun i => b.change[i] != 0
  let pivots := if axes.isEmpty then [none] else axes.map some
  pivots.flatMap fun i =>
    onSegment X a b (segment a b i false) ++ onSegment X a b (segment a b i true)

def choose (lower : Bool) (x y : Ratio) : Ratio :=
  if (if lower then x.num*y.den ≤ y.num*x.den else y.num*x.den ≤ x.num*y.den)
  then x else y

/-- Suggest a directed endpoint, then validate the pair independently
against every exact candidate before accepting any contraction. -/
def estimate (lower : Bool) (x : Ratio) : Option Word := do
  let D := x.den*scale^6
  let w ← nearestWord x.num D
  let z ← shiftedUnits w
  if (if lower then x.num < z*D else z*D < x.num) then
    return GradientOptimal.neighbor (!lower) w
  return w

/-- Inclusive keys of the finite binary64 values, collapsing both zeros. -/
def firstKey : Nat := 0x0010000000000001
def lastKey : Nat := 0xffefffffffffffff

/-- Enumerate in increasing order for rounding down and decreasing
order for rounding up. Choose the sign of an underflowed zero. -/
def wordAt (lower negative : Bool) (i : Nat) : Word :=
  let k := if lower then i else 2^64-i
  if k = 2^63 then (if negative then 2^63 else 0)
  else if k < 2^63 then 2^64-k else k-2^63

def lastTrue (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel+1, l, h =>
    if l = h then l else
    let mid := (l+h+1)/2
    if p mid then lastTrue p fuel mid h else lastTrue p fuel l (mid-1)

def outward (lower : Bool) (num D : Int) (w : Word) : Bool :=
  (shiftedUnits w).any fun z =>
    if lower then decide (z*D ≤ num) else decide (num ≤ z*D)

/-- Check the fast estimate against the inward neighbor. Otherwise
search the entire finite order in at most 64 comparisons. The final
coverage check still rejects values beyond the finite range. -/
def propose (lower : Bool) (x : Ratio) : Option Word :=
  let D := x.den*scale^6
  let good := outward lower x.num D
  let atKey := wordAt lower (decide (x.num < 0))
  let fallback := fun (_ : Unit) =>
    some (atKey (lastTrue (fun i => good (atKey i)) 64 firstKey lastKey))
  match estimate lower x with
  | none => fallback ()
  | some w => if good w && GradientOptimal.excludes lower w x.num D then some w else fallback ()

def covers (l u : Int) (x : Ratio) : Bool :=
  decide (0 < x.den ∧ l*scale^6*x.den ≤ x.num ∧ x.num ≤ u*scale^6*x.den)

def rounded (bits : F → Word) (word : Word → F) (xs : List Ratio) : Option (Bounds F) := do
  let some a := xs.head? | failure
  let l := word (← propose true (xs.foldl (choose true) a))
  let u := word (← propose false (xs.foldl (choose false) a))
  let some L := shiftedUnits (bits l) | failure
  let some U := shiftedUnits (bits u) | failure
  if xs.all (covers L U) then return ⟨l,u⟩
  failure

variable {M : Type → Type} [Monad M]

@[nospecialize]
def tighten (e : DirectedGradient.Engine F M) (bits : F → Word) (word : Word → F)
    (m : Model n h k) (X : Box F n) (P : Coord n h k → Bounds F) :
    M (Coord n h k → Bounds F) := do
  let I := GradientOptimal.box bits X
  let some G ← factors m I | return P
  GradientJoint.mapEntries P fun q => do
    unless e.lt (P q).lo (P q).hi do return some (P q)
    let f := G q
    return some (GradientJoint.retain e (P q) (rounded bits word (sweep I f.1 f.2)))

def evaluate (e : DirectedGradient.Engine F M) (bits : F → Word) (word : Word → F)
    (m : Model n h k) (base : Box F n → M (Option (Coord n h k → Bounds F)))
    (X : Box F n) : M (Option (Coord n h k → Bounds F)) := do
  let some P ← base X | return none
  return some (← tighten e bits word m X P)

/-- Direct all-or-nothing evaluation in raw binary64 words. No floating
point pass, refinement plan or tolerance is needed. -/
def direct {M : Type → Type} [Monad M] (m : Model n h k) (X : Box Int n) :
    M (Option (List (Bounds Word))) := do
  let some G ← factors m X | return none
  return (GradientOptimal.coordinates n h k).mapM fun q =>
    rounded id id (sweep X (G q).1 (G q).2)

end GeneralizedIntervalArithmetic.GradientRational
