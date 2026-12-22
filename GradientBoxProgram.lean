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

/-- Samples provide evidence for stopping only. The outer bound always
comes from a pass over the whole Cartesian product. -/
@[nospecialize]
def assess (eval : Box F n → m (Option (Q → Bounds F))) (X : Box F n) :
    m (Option (Table F Q)) := do
  let some G ← eval X | return none
  let L ← eval (cornerAt X (fun _ => false))
  let H ← eval (cornerAt X (fun _ => true))
  let A ← (if 2 ≤ n then eval (cornerAt X (fun i => i.val % 2 == 0)) else pure none)
  let B ← (if 2 ≤ n then eval (cornerAt X (fun i => i.val % 2 == 1)) else pure none)
  return some fun q =>
    let w := observe e (observe e ⟨(G q).hi,(G q).lo⟩ q L) q H
    ⟨G q, observe e (observe e w q A) q B⟩

def join (L R : Cell F) : Cell F :=
  ⟨hull e.mn e.mx ⟨L.box,R.box⟩, pool e L.evidence R.evidence⟩

def meet (P R : Cell F) : Cell F :=
  ⟨⟨e.mx P.box.lo R.box.lo, e.mn P.box.hi R.box.hi⟩, pool e P.evidence R.evidence⟩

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
def walk (eval : Box F n → m (Option (Q → Bounds F)))
    (plan : Box F n → Option (Table F Q) → m (Option (Fin n))) :
    Nat → Box F n → m (Option (Table F Q))
  | 0, X => assess e eval X
  | d+1, X => do
    let P ← assess e eval X
    let some i ← plan X P | return P
    let some v ← cut e (X i) | return P
    let L ← walk eval plan d (lower X i v)
    let R ← walk eval plan d (upper X i v)
    return merge e P L R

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
