import ExactSign
import AuditPolicy

namespace GeneralizedIntervalArithmetic.ExactSignChecks
open Binary64 HardwareAddition ExactSignProgram DirectedBackpropProgram

def half : Word := 0x3fe0000000000000
def one : Word := 0x3ff0000000000000
def neg : Word := 2^63

def single (w b l u : Word) : Option Bool :=
  certify (n := 1) (fun _ => w) b (fun _ => ⟨l, u⟩)

/-- 2⁻¹⁰⁷⁴ × ½ is strictly positive even though its directed lower endpoint is zero. -/
theorem positive_halfway : single half 0 1 1 = some true := by decide +kernel
theorem negative_halfway : single half 0 (neg + 1) (neg + 1) = some false := by decide +kernel

theorem negative_weight_box : single (neg + half) 0 (neg + 2) (neg + 1) = some true := by
  decide +kernel

theorem endpoints_and_crossing :
    single half 0 0 1 = none ∧ single half 0 (neg + 1) 0 = none ∧
    single half 0 (neg + 1) 1 = none ∧ single one neg neg 0 = none := by decide +kernel

theorem bias_scaling :
    single half (neg + 1) 1 1 = some false ∧
    single half (neg + 1) 2 2 = none ∧ single half (neg + 1) 3 3 = some true := by decide +kernel

theorem empty_input :
    certify (n := 0) Fin.elim0 1 Fin.elim0 = some true ∧
    certify (n := 0) Fin.elim0 neg Fin.elim0 = none := by decide +kernel

theorem invalid :
    single half 0 2 1 = none ∧ single 0x7ff0000000000000 0 1 1 = none ∧
    single half (2^64) 1 1 = none ∧ single one 0 0 0x7ff8000000000000 = none := by decide +kernel

def lt (a b : Int) := decide (a < b)

theorem fast_path (fallback : Unit → Option Bool) :
    resolve lt 0 ⟨1, 2⟩ fallback = some true ∧
    resolve lt 0 ⟨-2, -1⟩ fallback = some false := ⟨rfl, rfl⟩

/-- A recovered inactive row must not evaluate even a failing product. -/
theorem skip_inactive :
    backwardRow (m := Id) (n := 1) (fun _ _ => none) lt 0 (fun _ => ⟨1, 1⟩)
      ⟨2, 2⟩ ⟨3, 3⟩ ⟨-1, 0⟩ (fun _ => single (neg + half) 0 1 1) =
        some ⟨fun _ => ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by
  rw [show single (neg + half) 0 1 1 = some false by decide +kernel]
  rfl

end GeneralizedIntervalArithmetic.ExactSignChecks
#audit_namespace GeneralizedIntervalArithmetic.ExactSignChecks
