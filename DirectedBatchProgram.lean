import DirectedBackpropProgram

namespace GeneralizedIntervalArithmetic.DirectedBatchProgram
open HardwareAddition DirectedBackpropProgram DirectedReluProgram

abbrev Grad (F : Type) (n h : Nat) := (Fin h → Row F n) × Bounds F

variable {F : Type} {m : Type → Type} [Monad m] {n h k : Nat}

@[inline]
def fill (b : Bounds F) : Grad F n h :=
  (fun _ => ⟨fun _ => b, b, b⟩, b)

/-- Apply a directed operation once to each corresponding pair of coefficients. -/
def zipRow (op : Bounds F → Bounds F → m (Option (Bounds F))) (a b : Row F n) :
    m (Option (Row F n)) := do
  let some dw ← collect (fun i => op (a.dw i) (b.dw i)) | return none
  let some db ← op a.db b.db | return none
  let some dv ← op a.dv b.dv | return none
  return some ⟨dw, db, dv⟩

def zipGrad (op : Bounds F → Bounds F → m (Option (Bounds F))) (a b : Grad F n h) :
    m (Option (Grad F n h)) := do
  let some rows ← collect (fun j => zipRow op (a.1 j) (b.1 j)) | return none
  let some dc ← op a.2 b.2 | return none
  return some (rows, dc)

/-- Visit examples in index order. Abort on the first failed pass or addition. -/
@[nospecialize]
def accumulate (add : Bounds F → Bounds F → m (Option (Bounds F))) :
    {k : Nat} → (Fin k → m (Option (Grad F n h))) → Grad F n h → m (Option (Grad F n h))
  | 0, _, acc => pure (some acc)
  | k+1, sample, acc => do
    let some g ← sample 0 | return none
    let some next ← zipGrad add acc g | return none
    accumulate add (fun i : Fin k => sample i.succ) next

def sum (add : Bounds F → Bounds F → m (Option (Bounds F))) (zero : F)
    (sample : Fin k → m (Option (Grad F n h))) : m (Option (Grad F n h)) :=
  accumulate add sample (fill ⟨zero, zero⟩)

/-- Enclose the exact sample count using addition, avoiding a rounded Nat cast. -/
def count (add : Bounds F → Bounds F → m (Option (Bounds F))) (zero one : F) :
    Nat → m (Option (Bounds F))
  | 0 => pure (some ⟨zero, zero⟩)
  | k+1 => do
    let some c ← count add zero one k | return none
    add c ⟨one, one⟩

/-- Reject empty means. Divide only after summation. -/
def mean (add div : Bounds F → Bounds F → m (Option (Bounds F))) (zero one : F)
    (sample : Fin k → m (Option (Grad F n h))) : m (Option (Grad F n h)) := do
  if k = 0 then return none
  let some g ← sum add zero sample | return none
  let some c ← count add zero one k | return none
  zipGrad div g (fill c)

end GeneralizedIntervalArithmetic.DirectedBatchProgram
