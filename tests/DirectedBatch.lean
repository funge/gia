import DirectedBatch
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedBatchChecks
open DirectedBatchProgram HardwareAddition

def add (a b : Bounds ℚ) : Option (Bounds ℚ) := some ⟨a.lo + b.lo, a.hi + b.hi⟩
def divide (a b : Bounds ℚ) : Option (Bounds ℚ) :=
  if b.lo = b.hi ∧ 0 < b.lo then some ⟨a.lo / b.lo, a.hi / b.lo⟩ else none

def sample (a : Fin 3) : Option (Grad ℚ 1 1) :=
  some (fill (if a = 0 then ⟨1, 2⟩ else ⟨0, 0⟩))

def read (r : Option (Grad ℚ 1 1)) : Option (ℚ × ℚ × ℚ × ℚ) :=
  r.map fun (rows, dc) => ((rows 0).dw 0 |>.lo, (rows 0).db.hi, (rows 0).dv.lo, dc.hi)

theorem thirds :
    read (sum (m := Id) add 0 sample) = some (1, 2, 1, 2) ∧
    read (mean (m := Id) add divide 0 1 sample) = some (1/3, 2/3, 1/3, 2/3) := by
  decide +kernel

theorem empty :
    read (sum (m := Id) (k := 0) add 0 Fin.elim0) = some (0, 0, 0, 0) ∧
    read (mean (m := Id) (k := 0) add divide 0 1 Fin.elim0) = none := by
  decide +kernel

theorem failures :
    read (sum (m := Id) add 0 (fun i => if i = 2 then none else sample i)) = none ∧
    read (mean (m := Id) add (fun _ _ => none) 0 1 sample) = none ∧
    read (sum (m := Id) (fun _ _ => none) 0 sample) = none := by
  decide +kernel

end GeneralizedIntervalArithmetic.DirectedBatchChecks
#audit_namespace GeneralizedIntervalArithmetic.DirectedBatchChecks
