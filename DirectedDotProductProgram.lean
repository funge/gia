import HardwareBounds

namespace GeneralizedIntervalArithmetic.DirectedDotProductProgram
open HardwareAddition

/-- One traversal for the logical Id specialization and the compiled IO client.
Each coordinate completes multiplication before addition; failure stops traversal. -/
@[nospecialize]
def loop {F : Type} {m : Type → Type} [Monad m]
    (add mul : Bounds F → Bounds F → m (Option (Bounds F))) (acc : Bounds F) :
    {n : Nat} → (Fin n → Bounds F) → (Fin n → Bounds F) → m (Option (Bounds F))
  | 0, _, _ => pure (some acc)
  | n+1, I, J => do
    let some p ← mul (I 0) (J 0) | return none
    let some s ← add acc p | return none
    loop add mul s (fun i : Fin n => I i.succ) (fun i => J i.succ)

def run {F : Type} {m : Type → Type} [Monad m]
    (add mul : Bounds F → Bounds F → m (Option (Bounds F))) (zero : F)
    {n : Nat} (I J : Fin n → Bounds F) : m (Option (Bounds F)) :=
  loop add mul ⟨zero,zero⟩ I J

end GeneralizedIntervalArithmetic.DirectedDotProductProgram
