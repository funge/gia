import XorBridge
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorBridgeChecks
open SigmoidXorBatch (X Y)
noncomputable section

def value (n : ℕ) := (n:ℝ) * SigmoidBatch.objective .sum X Y
  (SigmoidIteration.iterate (1/2) .sum X Y (SigmoidGradient.real SigmoidXor.parameters) n)

theorem peak :
    StrictMonoOn value (Set.Iic 19558) ∧ StrictAntiOn value (Set.Ici 19558) ∧
    ∀ n : ℕ, n ≠ 19558 → value n < value 19558 :=
  XorBridge.global_peak

theorem rising (n : ℕ) (h : n < 19558) : value n < value (n+1) :=
  peak.1 h.le h (Nat.lt_succ_self n)

theorem falling (n : ℕ) (h : 19558 ≤ n) : value (n+1) < value n :=
  peak.2.1 h (h.trans (Nat.le_succ _)) (Nat.lt_succ_self n)

-- The first pair beyond the finite replay, and the unique equality case.
theorem restart : value 100001 < value 100000 := falling _ (by decide)
theorem equal_peak (n : ℕ) : value n = value 19558 ↔ n = 19558 := by
  refine ⟨fun h => ?_,fun e => e ▸ rfl⟩
  by_contra e
  exact (peak.2.2 n e).ne h

open XorBridge

-- (s + 2) * s = (s + 1)² - 1. This endpoint occurs in √(1 + 1/n).
theorem just_below_square :
    let s : ℤ := 2^64
    root (s+2) = s ∧ rootOk (s+2,s+2) = true := by
  decide +kernel

-- Two lines meet at the common endpoint but separate after a one-unit
-- overshoot on the dyadic grid. A boundary-only check would accept them.
private def leftBox : Slab := { blank with lo := 1, hi := 2, over := 1 }
private def rightBox : Slab :=
  { blank with lo := 2, hi := 3, b := fun _ => 2^64 }

theorem crossing : Slab.nests leftBox rightBox 0 0 ∧
    leftBox.link rightBox = false ∧
    leftBox.link { rightBox with b := fun _ => 0 } = true := by
  decide +kernel

end
end GeneralizedIntervalArithmetic.XorBridgeChecks

#audit_namespace GeneralizedIntervalArithmetic.XorBridgeChecks
