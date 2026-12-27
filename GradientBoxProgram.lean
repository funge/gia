import CertifiedGradientProgram

namespace GeneralizedIntervalArithmetic.GradientBox
open HardwareAddition DirectedGradient DirectedTwoHiddenProgram GradientLine
open CertifiedGradient (Witness)
open HardwareAffine (hull)

abbrev Box (F : Type) (n : Nat) := Fin n → Bounds F

structure Cell (F : Type) where
  box : Bounds F
  evidence : Witness F

abbrev Table (F Q : Type) := Q → Cell F

variable {F Q : Type} {n h k : Nat} {m : Type → Type} [Monad m] (e : Engine F m)

def lower (X : Box F n) (i : Fin n) (v : F) : Box F n :=
  fun j => if j = i then ⟨(X i).lo,v⟩ else X j

def upper (X : Box F n) (i : Fin n) (v : F) : Box F n :=
  fun j => if j = i then ⟨v,(X i).hi⟩ else X j

/-- Use one strictly interior word for both faces. The average need
not be exactly representable. Avoid a split that repeats the parent. -/
def cut (B : Bounds F) : m (Option F) := do
  let some M ← DirectedRefinement.midpoint e.toOps ⟨point B.lo,point B.hi⟩ | return none
  if e.lt B.lo M.lo && e.lt M.lo B.hi then return some M.lo
  if e.lt B.lo M.hi && e.lt M.hi B.hi then return some M.hi
  return none

def pool (x y : Witness F) : Witness F :=
  ⟨e.mn x.minUpper y.minUpper, e.mx x.maxLower y.maxLower⟩

def observe (w : Witness F) (q : Q) : Option (Q → Bounds F) → Witness F
  | none => w
  | some g => pool e w ⟨(g q).hi,(g q).lo⟩

def cornerAt (X : Box F n) (side : Fin n → Bool) : Box F n :=
  fun i => point (if side i then (X i).hi else (X i).lo)

abbrev Corners (n : Nat) := List (Fin n → Bool)

def standard (n : Nat) : Corners n :=
  [fun _ => false, fun _ => true] ++
    if 2 ≤ n then [fun i => i.val % 2 == 0, fun i => i.val % 2 == 1] else []

/-- Keep the original samples. Add at most one complementary pair, skipping
it when the slope signs already agree with a standard direction. -/
def guided (positive : Fin n → Bool) : Corners n :=
  let base := standard n
  if base.any (fun side => (List.finRange n).all fun i => side i == positive i)
  then base else base ++ [positive, fun i => !(positive i)]

/-- The signed slope of the residual steers corner selection. The sum of
absolute path contributions steers splitting even if paths cancel. Both
numbers are hints only. They never enter a bound or a sign certificate. -/
structure Influence where
  slope : Int
  mass : Nat
  deriving DecidableEq

/-- Compute once at the lower corner in fixed-point units, with `scale`
units per one. Keep the original integer products throughout. The first
and second preactivations have denominators scale² and scale³, respectively.
Both outputs have denominator scale³. A gate at zero here is merely a
guess for scheduling. The evaluator still requires its own strict sign. -/
def influences (scale : Int) (x : Fin n → Int) (W : Fin h → Fin n → Int)
    (b : Fin h → Int) (U : Fin k → Fin h → Int) (d v : Fin k → Int) :
    Vector Influence n :=
  let a := Vector.ofFn fun j : Fin h =>
    max 0 ((List.finRange n).foldl (fun z i => z + W j i * x i) (scale * b j))
  let delta := Vector.ofFn fun l : Fin k =>
    let z := (List.finRange h).foldl (fun z j => z + U l j * a[j]) (scale^2 * d l)
    if 0 < z then v l else 0
  let back := Vector.ofFn fun j : Fin h =>
    if a[j] = 0 then (⟨0,0⟩ : Influence) else
    (List.finRange k).foldl (fun r l =>
      let u := U l j * delta[l]
      ⟨r.slope + u, r.mass + u.natAbs⟩) ⟨0,0⟩
  Vector.ofFn fun i : Fin n =>
    (List.finRange h).foldl (fun (r : Influence) j =>
      let w := W j i
      ⟨r.slope + w * back[j].slope, r.mass + w.natAbs * back[j].mass⟩) ⟨0,0⟩

/-- Prefer larger path-weighted widths. Break ties by exact width,
then input order. With zero scores this reduces to widest first. -/
def choose (units : F → Int) (hint : Vector Influence n) (X : Box F n) :
    m (Option (Fin n)) := do
  let mut best := none
  let mut score := 0
  let mut width := 0
  for i in List.finRange n do
    let B := X i
    if e.lt B.lo B.hi then
      let w := (units B.hi - units B.lo).toNat
      let s := w * hint[i].mass
      if (score < s || (score == s && width < w)) && (← cut e B).isSome then
        best := some i
        score := s
        width := w
  return best

/-- Sampling changes only the evidence. Even an arbitrary list of proposed
directions has no authority over the outer enclosure or activation signs. -/
@[nospecialize]
def gather (eval : Box F n → m (Option (Q → Bounds F))) (X : Box F n) :
    Corners n → (Q → Witness F) → m (Q → Witness F)
  | [], w => pure w
  | side :: rest, w => do
    let sample ← eval (cornerAt X side)
    gather eval X rest (fun q => observe e (w q) q sample)

@[nospecialize]
def assess (eval : Box F n → m (Option (Q → Bounds F))) (X : Box F n)
    (sides : Corners n := standard n) : m (Option (Table F Q)) := do
  let some G ← eval X | return none
  let w ← gather e eval X sides (fun q => ⟨(G q).hi,(G q).lo⟩)
  return some fun q => ⟨G q, w q⟩

/-- Edge proposals use a strict interior word. A general sample can
also represent support corners or move several coordinates together. -/
inductive Trial (F : Type) (n : Nat) where
  | edge (side : Fin n → Bool) (axis : Fin n) (value : F)
  | sample (values : Fin n → F)

abbrev Suggest (F Q : Type) (n : Nat) :=
  Box F n → Table F Q → List (Trial F n)

def trialPoint (X : Box F n) : Trial F n → Box F n
  | .edge side axis value => fun i => if i = axis then point value else cornerAt X side i
  | .sample values => fun i => point (values i)

def accepted (finite : F → Bool) (X : Box F n) : Trial F n → Bool
  | .edge _ axis value => finite value && e.lt (X axis).lo value && e.lt value (X axis).hi
  | .sample values => (List.finRange n).all fun i =>
      finite (values i) && !e.lt (values i) (X i).lo && !e.lt (X i).hi (values i)

/-- Failed trials leave the evidence intact. Even a successful trial
changes only the witness pair, preserving the whole-box enclosure. -/
@[nospecialize]
def probe (finite : F → Bool) (eval : Box F n → m (Option (Q → Bounds F))) (X : Box F n) :
    List (Trial F n) → Table F Q → m (Table F Q)
  | [], G => pure G
  | p :: ps, G => do
    if accepted e finite X p then
      let sample ← eval (trialPoint X p)
      probe finite eval X ps (fun q => ⟨(G q).box, observe e (G q).evidence q sample⟩)
    else probe finite eval X ps G

@[nospecialize]
def visit (finite : F → Bool) (suggest : Suggest F Q n) (sides : Corners n)
    (eval : Box F n → m (Option (Q → Bounds F))) (X : Box F n) : m (Option (Table F Q)) := do
  let some G ← assess e eval X sides | return none
  return some (← probe e finite eval X (suggest X G) G)

def join (L R : Cell F) : Cell F :=
  ⟨hull e.mn e.mx ⟨L.box,R.box⟩, pool e L.evidence R.evidence⟩

def intersect (P R : Bounds F) : Bounds F :=
  ⟨e.mx P.lo R.lo, e.mn P.hi R.hi⟩

def meet (P R : Cell F) : Cell F :=
  ⟨intersect e P.box R.box, pool e P.evidence R.evidence⟩

/-- A complete pair of children can recover a failed parent. A partial
cover can never replace a parent, even when its one good half is tight. -/
@[inline]
def merge (P L R : Option (Table F Q)) : Option (Table F Q) :=
  match L, R with
  | some l, some r =>
    some fun q =>
      let c := join e (l q) (r q)
      match P with
      | none => c
      | some p => meet e (p q) c
  | _, _ => P

/-- The plan can stop or choose any coordinate. It never determines
the cut word or discards a child. All gradient blocks share one tree. -/
@[nospecialize]
def walkSampling (finite : F → Bool) (suggest : Suggest F Q n) (sides : Corners n) (eval : Box F n → m (Option (Q → Bounds F)))
    (plan : Box F n → Option (Table F Q) → m (Option (Fin n))) :
    Nat → Box F n → m (Option (Table F Q))
  | 0, X => visit e finite suggest sides eval X
  | d+1, X => do
    let P ← visit e finite suggest sides eval X
    let some i ← plan X P | return P
    let some v ← cut e (X i) | return P
    let L ← walkSampling finite suggest sides eval plan d (lower X i v)
    let R ← walkSampling finite suggest sides eval plan d (upper X i v)
    return merge e P L R

abbrev walkWith (sides : Corners n) (eval : Box F n → m (Option (Q → Bounds F)))
    (plan : Box F n → Option (Table F Q) → m (Option (Fin n))) :=
  walkSampling e (fun _ => false) (fun _ _ => []) sides eval plan

/-- Original four-corner policy. -/
abbrev walk (eval : Box F n → m (Option (Q → Bounds F)))
    (plan : Box F n → Option (Table F Q) → m (Option (Fin n))) :=
  walkWith e (standard n) eval plan

def read (G : Grad F n h k) : Coord n h k → Bounds F
  | .weight₁ j i => (G.1 j).dw i
  | .bias₁ j => (G.1 j).db
  | .weight₂ l j => (G.2.1 l).dw j
  | .bias₂ l => (G.2.1 l).db
  | .output l => (G.2.1 l).dv
  | .bias => G.2.2

@[nospecialize]
def evaluate (W : Fin h → Fin n → F) (b : Fin h → F) (U : Fin k → Fin h → F)
    (d v : Fin k → F) (c t : F) (X : Box F n) :
    m (Option (Coord n h k → Bounds F)) := do
  let G ← DirectedTwoHiddenProgram.run e.add e.mul e.sub e.mx e.lt e.zero e.cert W b U d v c X t
  return G.map read

def certified (tol : F) (r : Cell F) : m Bool :=
  CertifiedGradient.check e tol r.box r.evidence

end GeneralizedIntervalArithmetic.GradientBox
