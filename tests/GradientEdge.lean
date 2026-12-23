import GradientEdgeWitness
import AuditPolicy

namespace GeneralizedIntervalArithmetic.GradientEdgeChecks
open GradientLine GradientEdge

variable {n h k : ℕ}

def rangeOf (L : Line n h k) (q : Coord n h k) :=
  (extrema? L q).map fun (a,b) => (a.value,b.value)

noncomputable def square : Line 2 1 1 :=
  ⟨fun _ => ⟨1,2⟩,fun _ i => if i = 0 then 1 else -1,fun _ => 2,
    fun _ _ => 1,fun _ => 0,fun _ => 1,0,5/2⟩

noncomputable def witnesses (L : Line 2 1 1) :=
  (extrema? L (.weight₁ 0 0)).map fun (a,b) =>
    ((a.input 0,a.input 1,a.value),(b.input 0,b.input 1,b.value))

/- x(x-y-1/2) and its negative. The extremal value at (5/4,2) is
strictly outside the range of all four corner values. -/
set_option maxHeartbeats 3000000 in
theorem between_corners :
    witnesses square = some ((5/4,2,-25/16),(2,1,1)) ∧
    witnesses { square with W := fun _ i => if i = 0 then -1 else 1, b := fun _ => 3 } =
      some ((2,1,-1),(5/4,2,25/16)) := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem blocks :
    rangeOf square (.weight₁ 0 1) = some (-3,1/2) ∧
    rangeOf square (.bias₁ 0) = some (-3/2,1/2) ∧
    rangeOf square (.weight₂ 0 0) = some (-25/16,3/2) ∧
    rangeOf square (.bias₂ 0) = some (-3/2,1/2) ∧
    rangeOf square (.output 0) = some (-25/16,3/2) ∧
    rangeOf square .bias = some (-3/2,1/2) := by decide +kernel

/-- The minimum of x(x-y-z+1/2) needs two coordinates fixed at their
upper endpoints. None of the eight vertices attains it. -/
noncomputable def cube : Line 3 1 1 :=
  ⟨fun _ => ⟨1,2⟩,fun _ i => if i = 0 then 1 else -1,fun _ => 4,
    fun _ _ => 1,fun _ => 0,fun _ => 1,0,7/2⟩

set_option maxHeartbeats 3000000 in
theorem cube_edge :
    ((extrema? cube (.weight₁ 0 0)).map fun (a,b) =>
      (a.input 0,a.input 1,a.input 2,a.value,b.value)) =
      some (7/4,2,2,-49/16,1) := by decide +kernel

/-- All network data are dyadic but the minimizer of x(3x-8) is not. -/
noncomputable def nonDyadic : Line 1 1 1 :=
  ⟨fun _ => ⟨1,2⟩,fun _ _ => 3,fun _ => 0,fun _ _ => 1,
    fun _ => 0,fun _ => 1,0,8⟩

theorem rational_witness :
    ((extrema? nonDyadic (.weight₁ 0 0)).map fun (a,b) =>
      (a.input 0,a.value,b.input 0,b.value)) = some (4/3,-16/3,2,-4) := by decide +kernel

noncomputable def empty : Line 0 0 0 :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,3,1⟩

set_option maxHeartbeats 2000000 in
theorem degenerate :
    rangeOf empty .bias = some (2,2) ∧
    rangeOf { square with X := fun _ => ⟨1,1⟩ } (.weight₁ 0 0) = some (-1/2,-1/2) ∧
    rangeOf { square with b := fun _ => -2 } (.weight₁ 0 0) = none ∧
    rangeOf { square with b := fun _ => -2, d := fun _ => 1 } (.weight₁ 0 0) =
      some (0,0) := by decide +kernel

/- The main diagonal is safe for both crossings. A whole-box answer
also needs the off-diagonal edges and consistent signs across paths. -/
set_option maxHeartbeats 2000000 in
theorem reject :
    ({ square with b := fun _ => 1/2 }).Safe ∧
    ({ square with d := fun _ => -3/2 }).Safe ∧
    rangeOf { square with b := fun _ => 1/2 } .bias = none ∧
    rangeOf { square with d := fun _ => -3/2 } .bias = none ∧
    rangeOf { square with b := fun _ => 1 } .bias = none ∧
    rangeOf { square with X := fun _ => ⟨2,1⟩ } .bias = none := by decide +kernel

end GeneralizedIntervalArithmetic.GradientEdgeChecks
#audit_namespace GeneralizedIntervalArithmetic.GradientEdgeChecks
