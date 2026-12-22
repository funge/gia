import AdaptiveGradientProgram

namespace GeneralizedIntervalArithmetic.CertifiedGradient
open HardwareAddition DirectedGradient DirectedRefinement
open HardwareAffine (Form hull)
open AdaptiveGradient (tighten)

/-- These two numbers need not be ordered. Each bounds a different extremum. -/
structure Witness (F : Type) where
  minUpper : F
  maxLower : F

structure Result (F : Type) where
  box : Bounds F
  certified : Bool
  evidence : Witness F

variable {F : Type} {m : Type → Type} [Monad m] (e : Engine F m)

/-- The upper endpoint of a directed difference must clear the tolerance.
Comparison alone suffices for a nonpositive gap. -/
def gapOK (tol x y : F) : m Bool := do
  if !e.lt y x then return true
  let some r ← e.sub ⟨x,x⟩ ⟨y,y⟩ | return false
  return !e.lt tol r.hi

def check (tol : F) (P : Bounds F) (w : Witness F) : m Bool := do
  unless ← gapOK e tol w.minUpper P.lo do return false
  gapOK e tol P.hi w.maxLower

def sample (w : Witness F) (A B : Bounds F) : m (Witness F) := do
  let some v ← e.mul A B | return w
  return ⟨e.mn w.minUpper v.hi, e.mx w.maxLower v.lo⟩

def initial (I J : Form F) (P : Bounds F) : m (Witness F) := do
  let w : Witness F := ⟨P.hi,P.lo⟩
  if !e.lt P.lo P.hi then return w
  let v ← sample e w I.atZero J.atZero
  sample e v I.atOne J.atOne

structure Cut (F : Type) where
  a : Bounds F
  b : Bounds F
  witness : Witness F

def probe (I J : Form F) (w : Witness F) : m (Option (Cut F)) := do
  let some a ← midpoint e.toOps I | return none
  let some b ← midpoint e.toOps J | return none
  return some ⟨a,b,← sample e w a b⟩

def combine (L R : Result F) : Result F :=
  ⟨hull e.mn e.mx ⟨L.box,R.box⟩, L.certified && R.certified,
   ⟨e.mn L.evidence.minUpper R.evidence.minUpper,
    e.mx L.evidence.maxLower R.evidence.maxLower⟩⟩

/-- A terminal cell retains its enclosure. Only two successful gap tests
or two certified children can set the flag. The last level still samples
its midpoint, so an attained dyadic extremum can certify at the cap. -/
@[nospecialize]
def walk (tol : F) : Nat → Form F → Form F → Bounds F → Witness F → m (Result F)
  | 0, _, _, P, w => pure ⟨P,false,w⟩
  | d+1, I, J, P, w => do
    let Q ← tighten e I J P
    let cut ← probe e I J w
    let v := (cut.map Cut.witness).getD w
    if ← check e tol Q v then return ⟨Q,true,v⟩
    let some C := cut | return ⟨Q,false,w⟩
    let l ← walk tol d ⟨I.atZero,C.a⟩ ⟨J.atZero,C.b⟩ Q C.witness
    let r ← walk tol d ⟨C.a,I.atOne⟩ ⟨C.b,J.atOne⟩ Q C.witness
    return combine e l r

/-- A missing baseline is unknown. A false flag still carries a valid
enclosure. The adapter checks that the requested absolute tolerance is finite. -/
@[nospecialize]
def search (tol : F) (I J : Form F) (cap : Nat) : m (Option (Result F)) := do
  if e.lt tol e.zero then return none
  let some P ← enclose e I J 0 | return none
  let w ← initial e I J P
  if ← check e tol P w then return some ⟨P,true,w⟩
  return some (← walk e tol cap I J P w)

/-- A witness found in either subtree can certify the opposite subtree.
This last check only changes the verdict, never the returned enclosure. -/
def finish (tol : F) (r : Result F) : m (Result F) := do
  if r.certified then return r
  return { r with certified := ← check e tol r.box r.evidence }

@[nospecialize]
def run (tol : F) (I J : Form F) (cap : Nat) : m (Option (Result F)) := do
  let some r ← search e tol I J cap | return none
  return some (← finish e tol r)

end GeneralizedIntervalArithmetic.CertifiedGradient
