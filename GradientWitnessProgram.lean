import GradientInteriorProgram

namespace GeneralizedIntervalArithmetic.GradientWitness
open GradientBox GradientLine GradientInterior

variable {F : Type} {n h k : Nat}

/-- Affine in the normalized box parameters. The offset is the value
at the all-low corner and each coefficient is the change across one axis. -/
structure Factor (n : Nat) where
  base : Int
  change : Vector Int n

structure Segment (n : Nat) where
  left : Vector Bool n
  right : Vector Bool n

/-- Both ends maximize the same signed support functional. The sign of
vᵢ matters when clearing its denominator. Break ties by minimizing or
maximizing B, moving all parallel generators together. -/
def segment (a b : Factor n) (i : Option (Fin n)) (upper : Bool) : Segment n :=
  let w := Vector.ofFn fun j : Fin n =>
    let t := match i with
      | none => a.change[j]
      | some i =>
        let v := b.change[i]
        let d := a.change[j]*v - a.change[i]*b.change[j]
        if 0 < v then d else -d
    if upper then t else -t
  let tip := fun (high : Bool) => Vector.ofFn fun j : Fin n =>
    decide (0 < w[j] ∨ (w[j] = 0 ∧ 0 < (if high then b.change[j] else -b.change[j])))
  ⟨tip false,tip true⟩

def restrict (a : Factor n) (s : Segment n) : Form :=
  let atSide := fun (p : Vector Bool n) => (List.finRange n).foldl
    (fun z i => if p[i] then z + a.change[i] else z) a.base
  let start := atSide s.left
  ⟨start,atSide s.right - start⟩

/-- Keep the rational parameter and value separate. Round only the
input of the winner, never its predicted gradient for certification. -/
structure Candidate (n : Nat) where
  path : Segment n
  num : Int
  den : Int
  valueNum : Int
  valueDen : Int

def candidates (a b : Factor n) (s : Segment n) (lower : Bool) (threshold : Int) :
    List (Candidate n) :=
  let x := restrict a s
  let y := restrict b s
  let c := x.start * y.start
  let d := (x.start+x.delta)*(y.start+y.delta)
  let ends : List (Candidate n) := [⟨s,0,1,c,1⟩,⟨s,1,1,d,1⟩]
  match vertex x y lower threshold with
  | none => ends
  | some (p,q) =>
    let linear := x.start*y.delta + y.start*x.delta
    ⟨s,p,q,2*q*c+linear*p,2*q⟩ :: ends

/-- Select at most one candidate per missing endpoint. A constant B
reduces to the two signed corners of A. -/
def best (a b : Factor n) (lower : Bool) (threshold : Int) :
    Option (Candidate n) := Id.run do
  let axes := (List.finRange n).filter fun i => b.change[i] != 0
  let mut winner : Option (Candidate n) := none
  for i in (if axes.isEmpty then [none] else axes.map some) do
    for upper in [false,true] do
      for p in candidates a b (segment a b i upper) lower threshold do
        let cutoff := threshold*p.valueDen
        if (if lower then cutoff < p.valueNum else p.valueNum < cutoff) then continue
        if let some q := winner then
          let left := p.valueNum*q.valueDen
          let right := q.valueNum*p.valueDen
          if (if lower then right ≤ left else left ≤ right) then continue
        winner := some p
  return winner

def realize (units : F → Int) (word : Binary64.Word → F) (X : Box F n)
    (p : Candidate n) : Option (Vector F n) := do
  let y ← (Array.ofFn fun i : Fin n => i).mapM fun i => do
    let endpoint := fun high => if high then (X i).hi else (X i).lo
    let l := endpoint p.path.left[i]
    let r := endpoint p.path.right[i]
    if p.num == 0 || p.path.left[i] == p.path.right[i] then return l
    if p.num == p.den then return r
    let raw ← nearestWord ((p.den-p.num)*units l + p.num*units r) p.den
    return word raw
  if hy : y.size = n then return ⟨y,hy⟩ else none

private def products (n h k : Nat) : List (Coord n h k) :=
  (List.finRange h).flatMap (fun j => (List.finRange n).map (.weight₁ j ·)) ++
  (List.finRange k).flatMap (fun l => (List.finRange h).map (.weight₂ l ·) ++ [.output l])

/-- Each form pass uses exactly the same anchor. The starts have scales
S⁴ and S³, so a tolerance in input units must be multiplied by S⁶. -/
def propose (m : Model n h k) (units : F → Int) (word : Binary64.Word → F)
    (tol : F) (X : Box F n) (G : Table F (Coord n h k)) : List (Vector F n) := Id.run do
  let some j := (List.finRange n).head? | return []
  let eps := units tol
  let mut gaps := []
  for q in products n h k do
    let g := G q
    let lo := units g.box.lo + eps
    let hi := units g.box.hi - eps
    if lo < units g.evidence.minUpper then gaps := (q,true,lo) :: gaps
    if units g.evidence.maxLower < hi then gaps := (q,false,hi) :: gaps
  if gaps.isEmpty then return []
  let S : Int := 2^1074
  let axes := Vector.ofFn (onAxis S m units X)
  let a : Factor n := ⟨axes[j].1.start,Vector.ofFn fun i => axes[i].1.delta⟩
  let scale := S^6
  let mut points := []
  for (q,lower,t) in gaps do
    let b : Factor n := ⟨(axes[j].2 q).start,Vector.ofFn fun i => (axes[i].2 q).delta⟩
    let some p := best a b lower (t*scale) | continue
    let some y := realize units word X p | continue
    points := y :: points
  return points

/-- Preserve the earlier edge trials. Skip repeated points, including
the corners already evaluated by assess. -/
def suggest (m : Model n h k) (units : F → Int) (word : Binary64.Word → F)
    (hint : Vector Influence n) (tol : F) : Suggest F (Coord n h k) n := fun X G => Id.run do
  let old := GradientInterior.suggest m units word hint tol X G
  let points := propose m units word tol X G
  if points.isEmpty then return old
  let sides := guided fun i => decide (0 < hint[i].slope)
  let key := fun (Y : Box F n) => Vector.ofFn fun i => units (Y i).lo
  let mut seen := sides.map (fun s => key (cornerAt X s)) ++ old.map (fun p => key (trialPoint X p))
  let mut extra := []
  for y in points do
    let k := y.map units
    if seen.contains k then continue
    seen := k :: seen
    extra := Trial.sample (fun i => y[i]) :: extra
  return old ++ extra

end GeneralizedIntervalArithmetic.GradientWitness
