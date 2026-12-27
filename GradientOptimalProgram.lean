import GradientWitnessProgram

namespace GeneralizedIntervalArithmetic.GradientOptimal
open HardwareAddition GradientBox GradientLine GradientInterior
open Binary64 (Word)

variable {F : Type} {n h k : Nat}

/-- One step in numerical order. Skip the other encoding of zero.
Stepping beyond the finite range produces an infinity, rejected below. -/
def neighbor (up : Bool) (w : Word) : Word :=
  if w % 2^63 = 0 then (if up then 1 else 2^63 + 1)
  else if w < 2^63 then (if up then w + 1 else w - 1)
  else if up then w - 1 else w + 1

def scale : Int := 2^1074

/-- An exact rational witness in units of 2⁻¹⁰⁷⁴. The denominator is
shared among all coordinates and must be positive. -/
structure Point (n : Nat) where
  num : Vector Int n
  den : Int
  deriving BEq

def inside (X : Box Int n) (x : Point n) : Bool :=
  decide (0 < x.den) && (List.finRange n).all fun i =>
    decide ((X i).lo*x.den ≤ x.num[i] ∧ x.num[i] ≤ (X i).hi*x.den)

def dot : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | n+1, a, b => a 0*b 0 + dot (n := n) (fun i => a i.succ) (fun i => b i.succ)

@[inline]
def liftModel (m : Model n h k) (D : Int) : Model n h k :=
  ⟨fun j i => m.W j i*D, fun j => m.b j*D, fun l j => m.U l j*D,
   fun l => m.d l*D, fun l => m.v l*D, m.offset*D⟩

/-- Store the lookup as a field so compiling a partial application does
not move the entire network pass or proposal search inside each lookup. -/
structure Lookup (Q A : Type) where
  get : Q → A

/-- Recompute all six blocks at one point without rounding. With S
units per one the two activation scales are S² and S³, the residual
scale is S⁴ and every returned coefficient has scale S⁷. -/
@[inline]
def gradient (S : Int) (m : Model n h k) (x : Fin n → Int) : Lookup (Coord n h k) Int :=
  let a := Vector.ofFn fun j => max 0 (dot (m.W j) x + m.b j*S)
  let b := Vector.ofFn fun l => max 0 (dot (m.U l) (fun j => a[j]) + m.d l*S^2)
  let e := dot m.v (fun l => b[l]) + m.offset*S^3
  let d := Vector.ofFn fun l : Fin k => if 0 < b[l] then e*m.v l else 0
  let g := Vector.ofFn fun j : Fin h =>
    if 0 < a[j] then dot (fun l => d[l]) (fun l => m.U l j) else 0
  ⟨fun
    | .weight₁ j i => g[j]*x i
    | .bias₁ j => g[j]*S
    | .weight₂ l j => d[l]*a[j]
    | .bias₂ l => d[l]*S^2
    | .output l => e*b[l]
    | .bias => e*S^3⟩

structure Score (Q : Type) where
  value : Q → Int
  divisor : Int

@[inline]
def score (m : Model n h k) (x : Point n) : Score (Coord n h k) :=
  let S := scale*x.den
  ⟨(gradient S (liftModel m x.den) (fun i => x.num[i])).get, x.den*S^6⟩

/-- At an endpoint itself, equality suffices. Otherwise the comparison
with its inward neighbor must be strict, even at the subnormal boundary. -/
def excludes (lower : Bool) (w : Word) (value divisor : Int) : Bool :=
  if (shiftedUnits w).any (fun z => z*divisor == value) then true
  else match shiftedUnits (neighbor lower w) with
    | none => false
    | some z => if lower then decide (value < z*divisor) else decide (z*divisor < value)

variable {Q : Type}

def check (P : Bounds Word) (samples : List (Score Q)) (q : Q) : Bool :=
  samples.any (fun s => excludes true P.lo (s.value q) s.divisor) &&
  samples.any (fun s => excludes false P.hi (s.value q) s.divisor)

def scores (m : Model n h k) (X : Box Int n) (xs : List (Point n)) :=
  (xs.filter (inside X)).map (score m)

def raw (bits : F → Word) (P : Bounds F) : Bounds Word := ⟨bits P.lo,bits P.hi⟩

def units (bits : F → Word) (a : F) := (shiftedUnits (bits a)).getD 0

def box (bits : F → Word) (X : Box F n) : Box Int n :=
  fun i => ⟨units bits (X i).lo,units bits (X i).hi⟩

@[inline]
def model (bits : F → Word) (W : Fin h → Fin n → F) (b : Fin h → F)
    (U : Fin k → Fin h → F) (d v : Fin k → F) (c T : F) : Model n h k :=
  let read := units bits
  ⟨fun j i => read (W j i),fun j => read (b j),fun l j => read (U l j),
    fun l => read (d l),fun l => read (v l),read c - read T⟩

/-- Keep the exact rational parameter from the zonotope selector.
Reduction keeps large common powers of two out of the verifier. -/
def interpolate (X : Box Int n) (p : GradientWitness.Candidate n) : Point n :=
  let g : Int := Int.ofNat (Nat.gcd p.num.natAbs p.den.natAbs)
  let t := p.num / g
  let D := p.den / g
  ⟨Vector.ofFn (fun i =>
    let atSide := fun high => if high then (X i).hi else (X i).lo
    (D-t)*atSide p.path.left[i] + t*atSide p.path.right[i]),D⟩

def corners (X : Box Int n) (sides : Corners n) : List (Point n) :=
  sides.map fun side => ⟨Vector.ofFn (fun i => if side i then (X i).hi else (X i).lo),1⟩

/-- Proposals carry no proof obligation. In particular, mask guesses
and candidate scores never participate in the endpoint comparison. -/
def proposals (m : Model n h k) (X : Box Int n) (sides : Corners n)
    (B : Coord n h k → Bounds Word) : List (Point n) := Id.run do
  let base := (corners X sides).eraseDups
  let some j := (List.finRange n).head? | return base
  let axes := Vector.ofFn (onAxis scale m id X)
  let a : GradientWitness.Factor n := ⟨axes[j].1.start,Vector.ofFn fun i => axes[i].1.delta⟩
  let factor := scale^6
  let mut points := base
  for q in GradientWitness.products n h k do
    if (B q).lo == (B q).hi then continue
    let b : GradientWitness.Factor n :=
      ⟨(axes[j].2 q).start,Vector.ofFn fun i => (axes[i].2 q).delta⟩
    for lower in [true,false] do
      let w := if lower then (B q).lo else (B q).hi
      let some t := shiftedUnits (neighbor lower w) | continue
      let some p := GradientWitness.best a b lower (t*factor) | continue
      let x := interpolate X p
      if !points.contains x then points := x :: points
  return points

@[inline]
def verdict (bits : F → Word) (m : Model n h k) (X : Box F n) (sides : Corners n)
    (G : Table F (Coord n h k)) : Lookup (Coord n h k) Bool :=
  let B := fun q => raw bits (G q).box
  let I := box bits X
  let samples := scores m I (proposals m I sides B)
  ⟨fun q => check (B q) samples q⟩

def coordinates (n h k : Nat) : List (GradientLine.Coord n h k) :=
  let first : List (GradientLine.Coord n h k) := (List.finRange h).flatMap fun j =>
    (List.finRange n).map (.weight₁ j ·) ++ [.bias₁ j]
  let second : List (GradientLine.Coord n h k) := (List.finRange k).flatMap fun l =>
    (List.finRange h).map (.weight₂ l ·) ++ [.bias₂ l, .output l]
  first ++ second ++ [.bias]

/-- A mixed stop permits each coordinate to discharge either criterion.
The caller reports the two verdicts separately. -/
def done {m : Type → Type} [Monad m] (e : DirectedGradient.Engine F m) (tol : F)
    (G : Table F (Coord n h k)) (tight : Coord n h k → Bool) : m Bool :=
  (coordinates n h k).allM fun q => do
    if tight q then return true
    GradientBox.certified e tol (G q)

end GeneralizedIntervalArithmetic.GradientOptimal
