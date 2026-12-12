import DirectedDotProductProgram

namespace GeneralizedIntervalArithmetic.DirectedReluProgram
open HardwareAddition

def affine {F : Type} {m : Type → Type} [Monad m]
    (add mul : Bounds F → Bounds F → m (Option (Bounds F))) (zero : F)
    {n : Nat} (W X : Fin n → Bounds F) (b : Bounds F) : m (Option (Bounds F)) := do
  let some d ← DirectedDotProductProgram.run add mul zero W X | return none
  add d b

def collect {A : Type} {m : Type → Type} [Monad m] :
    {n : Nat} → (Fin n → m (Option A)) → m (Option (Fin n → A))
  | 0, _ => pure (some Fin.elim0)
  | n+1, f => do
    let some a ← f 0 | return none
    let some as ← collect (fun i : Fin n => f i.succ) | return none
    return some (Fin.cases a as)

/-- Every hidden row sees the same input. A failed operation aborts the pass. -/
def run {F : Type} {m : Type → Type} [Monad m]
    (add mul : Bounds F → Bounds F → m (Option (Bounds F)))
    (mx : F → F → F) (zero : F) {n h : Nat}
    (W : Fin h → Fin n → Bounds F) (b V : Fin h → Bounds F)
    (c : Bounds F) (X : Fin n → Bounds F) : m (Option (Bounds F)) := do
  let some H ← collect (fun j => do
    let some p ← affine add mul zero (W j) X (b j) | return none
    return some ⟨mx zero p.lo, mx zero p.hi⟩) | return none
  affine add mul zero V H c

end GeneralizedIntervalArithmetic.DirectedReluProgram
