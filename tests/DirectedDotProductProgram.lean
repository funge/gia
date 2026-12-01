import DirectedDotProduct
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedDotProductProgramChecks
open HardwareAddition DirectedDotProductProgram

def inputs : Fin 2 → Bounds Nat := fun i => ⟨i.val+1,i.val+1⟩
def logged (label : String) (fail : Bool) (a b : Bounds Nat) :
    StateM (List String) (Option (Bounds Nat)) := do
  modify (· ++ [label])
  return if fail then none else some ⟨a.lo+b.lo,a.hi+b.hi⟩

theorem ordered_trace :
    ((run (logged "A" false) (logged "M" false) 0 inputs inputs).run []).2 =
      ["M","A","M","A"] := rfl

theorem first_mul_failure :
    (run (logged "A" false) (logged "M" true) 0 inputs inputs).run [] =
      (none,["M"]) := rfl

theorem first_add_failure :
    (run (logged "A" true) (logged "M" false) 0 inputs inputs).run [] =
      (none,["M","A"]) := rfl

theorem late_mul_failure :
    (run (logged "A" false) (fun a b => logged "M" (a.lo == 2) a b) 0 inputs inputs).run [] =
      (none,["M","A","M"]) := rfl

theorem empty_no_calls :
    (run (logged "A" true) (logged "M" true) 0
      (fun i : Fin 0 => nomatch i) (fun i : Fin 0 => nomatch i)).run [] =
      (some (⟨0,0⟩ : Bounds Nat),[]) := rfl

/-- Legacy pure evaluator and shared program are definitionally identical. -/
theorem pure_agreement {F : Type}
    (add mul : Bounds F → Bounds F → Option (Bounds F)) (z : F)
    (I J : Fin n → Bounds F) :
    run (m := Id) add mul z I J = DirectedDotProduct.run add mul z I J := rfl

end GeneralizedIntervalArithmetic.DirectedDotProductProgramChecks
#audit_namespace GeneralizedIntervalArithmetic.DirectedDotProductProgramChecks
