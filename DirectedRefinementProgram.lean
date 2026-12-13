import HardwareAffineProductProgram

namespace GeneralizedIntervalArithmetic.DirectedRefinement
open HardwareAddition HardwareAffine

structure Ops (F : Type) (m : Type → Type) where
  add : Bounds F → Bounds F → m (Option (Bounds F))
  sub : Bounds F → Bounds F → m (Option (Bounds F))
  mul : Bounds F → Bounds F → m (Option (Bounds F))
  mn : F → F → F
  mx : F → F → F
  half : Bounds F
  bubble : Bounds F

variable {F : Type} {m : Type → Type} [Monad m] (op : Ops F m)

/-- Halve before adding so large same-sign endpoints need no extra exponent. -/
def midpoint (I : Form F) : m (Option (Bounds F)) := do
  let some a ← op.mul op.half I.atZero | return none
  let some b ← op.mul op.half I.atOne | return none
  op.add a b

/-- A cover succeeds only if both closed children succeed. -/
@[nospecialize]
def cover : Nat → Form F → Form F → m (Option (Bounds F))
  | 0, I, J => do
    let some P ← product op.sub op.mul op.bubble I J | return none
    return some (hull op.mn op.mx P)
  | d+1, I, J => do
    let some a ← midpoint op I | return none
    let some b ← midpoint op J | return none
    let some L ← cover d ⟨I.atZero,a⟩ ⟨J.atZero,b⟩ | return none
    let some R ← cover d ⟨a,I.atOne⟩ ⟨b,J.atOne⟩ | return none
    return some (hull op.mn op.mx ⟨L,R⟩)

/-- Require a finite baseline. An unavailable level leaves the previous
answer intact, and later levels can still improve it. -/
@[nospecialize]
def refine (I J : Form F) : Nat → m (Option (Bounds F))
  | 0 => op.mul (hull op.mn op.mx I) (hull op.mn op.mx J)
  | d+1 => do
    let some P ← refine I J d | return none
    let some R ← cover op d I J | return some P
    return some ⟨op.mx P.lo R.lo, op.mn P.hi R.hi⟩

end GeneralizedIntervalArithmetic.DirectedRefinement
