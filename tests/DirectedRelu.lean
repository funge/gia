import DirectedRelu
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedReluChecks
open HardwareAddition

private def point (x : Int) : Bounds Int := ⟨x,x⟩

private def add (a b : Bounds Int) : Option (Bounds Int) :=
  some ⟨a.lo + b.lo, a.hi + b.hi⟩

-- Exact point fixtures; native interval multiplication is tested separately.
private def mul (a b : Bounds Int) : Option (Bounds Int) :=
  if a.lo == a.hi && b.lo == b.hi then some (point (a.lo*b.lo)) else none

-- Both hidden rows receive the same x; only the positive one survives.
theorem shared_input : DirectedReluProgram.run (m := Id) add mul max 0
    (n := 1) (h := 2) (fun j _ => point (if j = 0 then 2 else -3))
    (fun _ => point (-1)) (fun _ => point 4) (point 7) (fun _ => point 3)
    = some (point 27) := rfl

theorem zero_hidden : DirectedReluProgram.run (m := Id) add mul max 0
    (n := 1) (h := 0) (fun j => Fin.elim0 j)
    Fin.elim0 Fin.elim0 (point 7) (fun _ => point 3) = some (point 7) := rfl

theorem failed_hidden : DirectedReluProgram.run (m := Id) add mul max 0
    (n := 1) (h := 1) (fun _ _ => point 2)
    (fun _ => point 0) (fun _ => point 0) (point 7) (fun _ => ⟨-1, 1⟩)
    = none := rfl

end GeneralizedIntervalArithmetic.DirectedReluChecks

#audit_namespace GeneralizedIntervalArithmetic.DirectedReluChecks
