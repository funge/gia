import DirectedGradientProgram

namespace GeneralizedIntervalArithmetic.AdaptiveGradient
open HardwareAddition DirectedRefinement DirectedGradient
open HardwareAffine (Form hull)

variable {F : Type} {m : Type → Type} [Monad m] (e : Engine F m)

/-- Samples guide the work only. Never substitute their range for a cell. -/
def settled (P : Bounds F) (samples : Option (Bounds F)) : Bool :=
  match samples with
  | none => false
  | some S => !e.lt P.lo S.lo && !e.lt S.hi P.hi

/-- A missing chord leaves the inherited bound in force for this cell. -/
def tighten (I J : Form F) (P : Bounds F) : m (Bounds F) := do
  let some Q ← cover e.toOps 0 I J | return P
  return ⟨e.mx P.lo Q.lo, e.mn P.hi Q.hi⟩

def seed (I J : Form F) : m (Option (Bounds F)) := do
  let some ends ← HardwareAffine.combine e.mul I J | return none
  return some (hull e.mn e.mx ends)

structure Cut (F : Type) where
  a : Bounds F
  b : Bounds F
  samples : Option (Bounds F)

/-- Compare against samples on the path before and after sampling the
midpoint. A failed sample gives no evidence for stopping. -/
@[nospecialize]
def bisect (I J : Form F) (P : Bounds F) (S : Option (Bounds F)) :
    m (Option (Cut F)) := do
  if settled e P S then return none
  let some a ← midpoint e.toOps I | return none
  let some b ← midpoint e.toOps J | return none
  let v ← e.mul a b
  let T := match S, v with
    | some r, some s => some (hull e.mn e.mx ⟨r,s⟩)
    | _, _ => S
  if settled e P T then return none
  return some ⟨a,b,T⟩

/-- Each split retains both children. The depth cap bounds each path
independently, even if floating-point midpoints cease to move. -/
@[nospecialize]
def walk : Nat → Form F → Form F → Bounds F → Option (Bounds F) → m (Bounds F)
  | 0, _, _, P, _ => pure P
  | d+1, I, J, P, S => do
    let some C ← bisect e I J P S | return P
    let L := (⟨I.atZero,C.a⟩ : Form F)
    let M := (⟨J.atZero,C.b⟩ : Form F)
    let R := (⟨C.a,I.atOne⟩ : Form F)
    let N := (⟨C.b,J.atOne⟩ : Form F)
    let l ← walk d L M (← tighten e L M P) C.samples
    let r ← walk d R N (← tighten e R N P) C.samples
    return hull e.mn e.mx ⟨l,r⟩

/-- Match uniform depths zero and one. Reuse the baseline's strict
zero-factor shortcut and keep every successful baseline available. -/
@[nospecialize]
def run (I J : Form F) (depth : Nat) : m (Option (Bounds F)) := do
  let some P ← enclose e I J 0 | return none
  if !e.lt P.lo P.hi then return some P
  match depth with
  | 0 => return some P
  | 1 => return some (← tighten e I J P)
  | d+2 => return some (← walk e (d+1) I J (← tighten e I J P) (← seed e I J))

end GeneralizedIntervalArithmetic.AdaptiveGradient
