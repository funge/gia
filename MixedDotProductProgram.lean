import DirectedDotProductProgram

namespace GeneralizedIntervalArithmetic.MixedDotProductProgram
open HardwareAddition

/-- Two paired directed additions; stop before the upper request if the lower fails. -/
def addBounds {F : Type} {m : Type → Type} [Monad m]
    (add : F → F → m (Option (F × F))) (I J : Bounds F) : m (Option (Bounds F)) := do
  let some l ← add I.lo J.lo | return none
  let u ← add I.hi J.hi
  return assemble (some l) u

/-- Product words and accumulator words share the output format; input words may
have a different interpretation. Successful exact products are singleton bounds. -/
def run {H F : Type} {m : Type → Type} [Monad m]
    (product : H → H → m (Option F))
    (add : Bounds F → Bounds F → m (Option (Bounds F))) (zero : F)
    {n : Nat} (I J : Fin n → H) : m (Option (Bounds F)) :=
  DirectedDotProductProgram.run add (fun a b => do
    let some p ← product a b | return none
    return some ⟨p,p⟩) zero I J

end GeneralizedIntervalArithmetic.MixedDotProductProgram
