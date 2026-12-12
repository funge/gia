import MixedDotProduct
import AuditPolicy
import Mathlib.Data.Fin.VecNotation

namespace GeneralizedIntervalArithmetic.MixedDotProductChecks
open HardwareAddition

def product (a b : ℚ) : Option ℚ := some (a*b)
def add (a b : Bounds ℚ) : Option (Bounds ℚ) := some ⟨a.lo+b.lo,a.hi+b.hi⟩
def decode (q : ℚ) : Option ℝ := some q

theorem product_exact : MixedDotProduct.ProductExact decode decode product := by
  simp [MixedDotProduct.ProductExact,decode,product]

theorem add_sound : HardwareIntervalOps.OpSound decode add (· + ·) := by
  intro I J O x y hr hx hy
  have h : (⟨I.lo+J.lo,I.hi+J.hi⟩ : Bounds ℚ) = O := Option.some.inj hr
  subst O
  rcases hx with ⟨l,u,hl,hu,hx,hx'⟩
  rcases hy with ⟨m,v,hm,hv,hy,hy'⟩
  simp only [decode,Option.some.injEq] at hl hu hm hv
  subst l; subst u; subst m; subst v
  exact ⟨_,_,by simp [decode],by simp [decode],add_le_add hx hy,add_le_add hx' hy'⟩

theorem fixed_weights : MixedDotProductProgram.run (m := Id) product add 0
    (![2,-1] : Fin 2 → ℚ) ![3,4] = some ⟨2,2⟩ := by
  norm_num [MixedDotProductProgram.run,DirectedDotProductProgram.run,
    DirectedDotProductProgram.loop,product,add]

theorem fixed_weights_enclose : Contains decode (⟨2,2⟩ : Bounds ℚ)
    (IntervalDotProduct.dot (![2,-1] : Fin 2 → ℝ) ![3,4]) := by
  apply MixedDotProduct.run_encloses product_exact add_sound
    (show decode 0 = some 0 by simp [decode]) _ _ fixed_weights
  · intro i; fin_cases i <;> norm_num [decode]
  · intro i; fin_cases i <;> norm_num [decode]

theorem cancellation_exact : (65504:ℚ)^2 + ((2:ℚ)^(-24:ℤ))^2 - 65504^2 =
    (2:ℚ)^(-48:ℤ) := by norm_num

/-- Fail on the first product: no later product or addition is requested. -/
def traceFailure : Option (Bounds ℚ) × List Nat :=
  (MixedDotProductProgram.run (m := StateM (List Nat))
    (fun _ _ => do modify (· ++ [1]); return none)
    (fun _ _ => do modify (· ++ [2]); return none) (0:ℚ)
    (![1,2] : Fin 2 → ℚ) ![3,4]).run []

theorem first_failure_trace : traceFailure = (none,[1]) := by rfl

def traceAddFailure : Option (Bounds ℚ) × List Nat :=
  (MixedDotProductProgram.run (m := StateM (List Nat))
    (fun a b => do modify (· ++ [1]); return some (a*b))
    (fun _ _ => do modify (· ++ [2]); return none) (0:ℚ)
    (![1,2] : Fin 2 → ℚ) ![3,4]).run []

theorem add_failure_trace : traceAddFailure = (none,[1,2]) := by rfl

theorem empty_no_calls :
    (MixedDotProductProgram.run (m := StateM (List Nat))
      (fun (_ _ : ℚ) => do modify (· ++ [1]); return none)
      (fun _ _ => do modify (· ++ [2]); return none) (0:ℚ)
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)).run [] =
      (some ⟨0,0⟩,[]) := by rfl

#audit_namespace GeneralizedIntervalArithmetic.MixedDotProductChecks
end GeneralizedIntervalArithmetic.MixedDotProductChecks
