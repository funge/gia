import DirectedBackprop
import BinaryFormatReuse
import NearestMinimizers
import AuditPolicy

namespace GeneralizedIntervalArithmetic.DirectedBackpropChecks
open DirectedBackpropProgram HardwareAddition BinaryFormatReuse DiscreteDemotion NearestMinimizers

def tiny : ℚ := 2 ^ (-1074 : ℤ)

theorem tie_bits : Binary64.decode 0 = some 0 ∧ Binary64.decode 1 = some tiny ∧
    Binary64.fraction 0 % 2 = 0 ∧ Binary64.fraction 1 % 2 = 1 := by
  simp [Binary64.decode, Binary64.fraction, Binary64.exponent, Binary64.sign, tiny]
  norm_num

/-- At the subnormal midpoint the exact product is positive. Both neighbors
are nearest, with the even low bit on zero. The directed result retains both. -/
theorem halfway :
    let z := (tiny : ℝ) * (1/2)
    0 < z ∧ DirectedOperationAlgebra.Rounded binaryValues z 0 tiny ∧
      NearestReal binaryValues z 0 ∧ NearestReal binaryValues z tiny := by
  have h0 : (0 : ℚ) ∈ binaryValues := (mem_binaryValues _).2 ⟨0, by decide, tie_bits.1⟩
  have ht : tiny ∈ binaryValues := (mem_binaryValues _).2 ⟨1, by decide, tie_bits.2.1⟩
  have gap (q : ℚ) (hq : q ∈ binaryValues) : q ≤ 0 ∨ tiny ≤ q := by
    rcases le_or_gt q 0 with h | h
    · exact .inl h
    · exact .inr (positive_minimum ((Binary64Format.repaired_iff_binaryValues q).2 hq) h)
  have hp : 0 < tiny := by unfold tiny; positivity
  have hpr : (0 : ℝ) < tiny := by exact_mod_cast hp
  dsimp only
  refine ⟨by positivity, (DirectedOperationAlgebra.rounded_iff_extremal _ _ _ _).2 ?_,
    (tie_iff _ _ _ _ hp).2 ⟨h0, ht, by push_cast; ring, gap⟩⟩
  refine ⟨h0, ht, by push_cast; positivity, by linarith, ?_, ?_⟩
  · intro q hq hle
    exact (gap q hq).resolve_right (fun h => by
      have : (tiny : ℝ) ≤ q := by exact_mod_cast h
      linarith)
  · intro q hq hle
    exact (gap q hq).resolve_left (fun h => by
      have : (q : ℝ) ≤ 0 := by exact_mod_cast h
      linarith)

def lt (a b : ℚ) := decide (a < b)
def point (a : ℚ) : Bounds ℚ := ⟨a,a⟩
def product (a b : Bounds ℚ) : StateM Nat (Option (Bounds ℚ)) := do
  modify (· + 1)
  return some (point (a.lo * b.lo))

def checkRow (p : Bounds ℚ) :=
  (backwardRow product lt 0 (fun _ : Fin 1 => point 2) (point 3) (point 4) p).run 0

theorem rounded_zero_unknown : checkRow ⟨0,tiny⟩ = (none,0) := by
  have h : ¬tiny < 0 := not_lt_of_ge (by unfold tiny; positivity)
  simp [checkRow, backwardRow, resolve, lt, h]

theorem upper_zero_unknown : checkRow ⟨-1,0⟩ = (none,0) := rfl
theorem kink_unknown : checkRow (point 0) = (none,0) := rfl
theorem crossing_unknown : checkRow ⟨-1,1⟩ = (none,0) := rfl

theorem inactive_no_products : checkRow (point (-2)) =
    (some ⟨fun _ => point 0, point 0, point 0⟩, 0) := rfl

theorem active_products : (checkRow (point 2)).2 = 3 := rfl

end GeneralizedIntervalArithmetic.DirectedBackpropChecks
#audit_namespace GeneralizedIntervalArithmetic.DirectedBackpropChecks
